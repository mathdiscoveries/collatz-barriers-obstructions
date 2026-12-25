# Checks of the height-reserve certificates

**What the programs compute.** `check_height_reserve.py` checks the decimal
certificate for s = 1247/2500 in whole numbers. `check.py` builds and checks
the certificates for the classical map modulo 3^9, 3^10, 3^12 and 3^14.

**Which statement rests on them.** Theorem 11 (inverse-tree reserve
certificates): `check.py -k 14` for the exponent 7/8, and
`check_height_reserve.py` for the exponent 1247/2500.

**How to run them.** Python 3 with NumPy.

    python3 check_height_reserve.py      # 13 seconds
    python3 check.py -k 9
    python3 check.py -k 14               # 9 minutes

**Expected output.** `Passed` for the first; for `-k 14`, minimum 1344442,
minimum weighted margin 4671 and uniform root factor denominator 846.

**What was rerun, on 25 December 2026.** The first and the third command, with these
results.
