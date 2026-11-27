"""Build the pinned, unmodified Christol theorem in the environment of check-shiu.sh."""
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI Codex

import os
from pathlib import Path

from pinned_lean import compile_modules

REVISION = "d449384ea027f29c4f944bae7c0e3681113567b6"
MODULES = (
    ("Ruliology.CellularAutomata.Rule30Jen", "451db5cf002a71e72e814b2dd46ad6e6d78a217068ba6d619bc45e9bc9d19115"),
    ("Ruliology.CellularAutomata.Rule30Prize", "25989e0f55516b82b11dd848ed32c93d964ca0561a5e14752a2ac8ce70652b63"),
    ("Rule30Equivalents.Basic", "c72f8d4aa6f453e3e3103e6b075b5db65d596b0bd29dc1e4867a069397de0451"),
    ("Rule30Equivalents.OmegaRegular", "46664008c4ef5620c7afc48fda2ddfa420d668816b4d3425231b1deace3585d6"),
    ("Rule30Equivalents.Automatic", "6e2420d1a06ab65021c30109a87be5796cb94558795cbe35a59a02feb567a5fd"),
    ("Rule30Equivalents.Cobham", "e0213fba473d03b3c55fd952831ffb2a8d435feb04b4cdf35b49ce017945e49c"),
    ("Rule30Equivalents.ShiftOrbit", "d2e0dee3c2e54014e750638f337b24b8137e007021e3d97181d2bb79133c7da9"),
    ("Ruliology.CellularAutomata.Rule30MaskedJen", "93912ea760df1968d1097de1133bc3499e34e3eb214ceda3889a2657b7e93ce0"),
    ("Ruliology.CellularAutomata.Rule30StripCertificates", "dbede33158e337225e942ebfcdbf9b81b6563b3300f10ac62cf198bf03a21cdb"),
    ("Rule30Equivalents.WordsAutomata", "c8b62959de2e21f915a814d1bcf1523186081c090c61316cf07dfca05ce3075e"),
    ("Rule30Equivalents.LinearRelations", "0327c1d2f183a17a8f1646c325da3c6ad300a85c6b1549e05880411315dd864d"),
    ("Rule30Equivalents.Holonomic", "28418757d4c882c20aa8445a30c15f4532a6d33b0a367f275f05755cf610d576"),
    ("Rule30Equivalents.DFinite", "765ae3089e215604992da3f8c03e97be4c5950d9036c3e5540b8fd60aa313c73"),
    ("Rule30Equivalents.Transcendence", "682cf68a8c6f6e2dea0d5bc9a52d8b86e20a092d2b48fc696463ff9cf77ac2c9"),
    ("Rule30Equivalents.AlgebraicDFinite", "a9905bf2bfa4bc0985c9f0080f175650ee2088182ee4af1fffedeae461332f5e"),
    ("Rule30Equivalents.Christol", "377ef4c656fa5b7fcc0459d6b684722c54a09e317cf221ab85a26bfa36a655bd"),
)


if __name__ == "__main__":
    scratch = Path(os.environ["PROOF_VERIFY_ROOT"])
    lean = scratch / "elan/toolchains/leanprover--lean4---v4.33.0/bin/lean"
    compile_modules(lean, os.environ, scratch / "christol/source", scratch / "christol/build",
                    REVISION, MODULES)
