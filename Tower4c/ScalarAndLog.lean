import Tower4c.Rat

namespace Tower4c

open Q

-- Exact rational constants pinned to ZachL111/two-regime-tower & refined interpolation
def qLAM       : Q := Q.mkPos (58051852769) (100000000000)
def qDON4C4    : Q := Q.mkPos (4535301) (7812500)
def qLEWIS_MU  : Q := Q.mkPos (5805185281) (10000000000)
def qMU        : Q := Q.mkPos (362824080073) (625000000000)

def qN0        : Q := ofNat 98304
def qB         : Q := Q.mkPos (12288) (10351)
def qR_rad     : Q := Q.mkPos (36217) (98304)
def qG         : Q := Q.mkPos (-63737856) (374882167)
def qK         : Q := Q.mkPos (743) (100000)

def qC         : Q := Q.mkPos (3867027) (10000000)
def qD         : Q := Q.mkPos (16411) (250000)
def qE         : Q := Q.mkPos (1549) (500000000)
def qGAP_MARK  : Q := Q.mkPos (5653) (200000000000000)
def qGAP_PRE   : Q := Q.mkPos (137) (1000000000000)
def qORD_EPS   : Q := Q.mkPos (929) (250000)
def qSEL_EPS   : Q := Q.mkPos (1) (1000000)
def qSTAGE2_UB : Q := Q.mkPos (1621) (1250)
def qSIGNED    : Q := Q.mkPos (1217) (1000)

-- Pinned two-regime-tower profile bounds (exact rationals from A.cubic_Q_constants & A constants)
def qQ_min_A      : Q := Q.mkPos (2443764544301705678273103455141991064425166359855058254111331118840839553) (5438242285611358011318568458405602491681928110824021604566321933750000000)
def qM3_max_A     : Q := Q.mkPos (14988050544441676292432931267448368343580336928) (143319480378094158501164270259523537307959856125)
def qM4_abs_max_A : Q := Q.mkPos (92964748344422197767200) (675794153327951389645419)
def qM5_abs       : Q := Q.mkPos (424750000) (58051852769)
def qEta1         : Q := Q.mkPos (-146711) (1000000)
def qEta2         : Q := Q.mkPos (8579) (1000000)
def qEpsPos       : Q := Q.mkPos (3) (5000000)
def qEpsNeg       : Q := Q.mkPos (37) (10000000)

def cMark1e6 : List Nat := [248097, 248870, 249646, 250424, 251205, 251989, 252775, 201671, 202327, 202985, 203646, 204309, 204974, 205642, 206312, 206985, 207660, 208337, 209017, 209699, 210384, 211072, 211761, 210848]
def cPre1e6  : List Nat := [764808, 764740, 764601, 764532, 764382, 764313, 764171, 764102, 763957, 763888, 763743, 763674, 763529, 763459, 763314, 763244, 763098, 763028, 762882, 762812, 762666, 762595, 762449, 762378, 762229, 762158, 762014, 761942, 761795, 761724, 761577, 761505, 761357, 761285, 761138, 761065, 760917, 760844, 760697, 760623, 760475, 760402, 760254, 760180, 760032, 759958, 759809, 759735, 759586, 759512, 759363, 759288, 759139, 759064, 758832, 758757, 758523, 758448, 758214, 758139, 757904, 757829, 757594, 757519, 757284, 757209, 756974, 756900, 756663, 756588, 756353, 756278, 756042, 755968, 755731, 755657, 755421, 755347, 755110, 755036, 754800, 754726, 754488, 754414, 754177, 754103, 753867, 753793, 753556, 753482, 753244, 753170, 752933, 752859]

/-- Strict rate leapfrog: LAM < Don2026-4c4 (0.580518528000) < ZachL111 (0.580518528100) < MU (0.5805185281168). -/
def checkRateOrder : Bool :=
  lt qLAM qDON4C4 && lt qDON4C4 qLEWIS_MU && lt qLEWIS_MU qMU

theorem rate_order_proved : checkRateOrder = true := by decide +kernel

/-- Exact constant inequalities matching verify_4c_refined.py coefficient_checks. -/
def checkScalarConstants : Bool :=
  let two := ofNat 2
  let three := ofNat 3
  let four := ofNat 4
  let eight := ofNat 8
  -- Positive memory gain C
  let c_lhs := qQ_min_A - qM3_max_A * qK / two - qM4_abs_max_A * sq qK / four - qM5_abs * pow qK 3 / eight
  let ok_C := gt c_lhs (two * qLAM * qC)
  -- Proxy derivative gain D
  let d_lhs := (-qEta1) + two * qEta2 / three
  let ok_D := gt d_lhs (four * qLAM * qD)
  -- Negative memory gain E
  let ok_E := lt (qEpsPos * (ofNat 1 + qK / (four * qLAM))) (qEpsNeg - qE)
  -- Ordinary upper bound ORD_EPS
  let ord_lhs := qK / two + pow qK 3 + pow qK 4 + pow qK 5 + qC * pow qK 3 / four + qD * pow qK 3 / two + qE * sq qK / two
  let ok_ord := lt ord_lhs qORD_EPS
  -- Selector upper bound SEL_EPS (using exact max of cMark1e6 and cPre1e6)
  let maxCM := mkPos ((cMark1e6.foldl Nat.max 0 : Nat) : Int) 1000000
  let maxCP := mkPos ((cPre1e6.foldl Nat.max 0 : Nat) : Int) 1000000
  let ok_sel := lt (maxCM * sq (ofNat 37 * qB / qN0) / (four * qLAM)) qSEL_EPS
             && lt (maxCP * sq (ofNat 10 * qB / qN0) / (four * qLAM)) qSEL_EPS
  -- Second-stage upper bound STAGE2_UB
  let ok_st2 := lt ((ofNat 1 + qORD_EPS) * three / (four * qLAM)) qSTAGE2_UB
  -- Signed curvature bound
  let ok_curv := lt (mkPos 7 2 - three * sq qB * mkPos 108 100 / two) qSIGNED
  -- Gap ordering & selector lengths
  let ok_gap := lt qGAP_MARK qGAP_PRE
  let ok_lists := (cMark1e6.length == 24) && (cPre1e6.length == 94)
               && cMark1e6.all (· > 200000) && cPre1e6.all (· > 750000)
  ok_C && ok_D && ok_E && ok_ord && ok_sel && ok_st2 && ok_curv && ok_gap && ok_lists

theorem scalar_constants_proved : checkScalarConstants = true := by decide +kernel

/-- Exact 24-term atanh rational logarithm conversion proving:
    2.505331884269846 < C_4c(MU) < 2.505331884269847 < 2.505331884336506 (ZachL111) < 2.505331884734 (Don2026-4c4)
    2.085825612729264 < C_nat(MU) < 2.085825612729265. -/
def checkC4cConversion : Bool :=
  let (lo_mu, hi_mu) := logInterval24 (inv qMU)
  let (lo_2, hi_2) := logInterval24 (ofNat 2)
  let c4c_sq_lo := ofNat 8 * lo_mu / hi_2
  let c4c_sq_hi := ofNat 8 * hi_mu / lo_2
  let c4c_lo := mkPos 2505331884269846 1000000000000000
  let c4c_hi := mkPos 2505331884269847 1000000000000000
  let zach_lo := mkPos 2505331884336506 1000000000000000
  let don_hi  := mkPos 2505331884734    1000000000000
  let cnat_sq_lo := ofNat 8 * lo_mu
  let cnat_sq_hi := ofNat 8 * hi_mu
  let cnat_lo := mkPos 2085825612729264 1000000000000000
  let cnat_hi := mkPos 2085825612729265 1000000000000000
  lt (sq c4c_lo) c4c_sq_lo && lt c4c_sq_lo c4c_sq_hi && lt c4c_sq_hi (sq c4c_hi)
  && lt c4c_hi zach_lo && lt zach_lo don_hi
  && lt (sq cnat_lo) cnat_sq_lo && lt cnat_sq_lo cnat_sq_hi && lt cnat_sq_hi (sq cnat_hi)

theorem c4c_conversion_proved : checkC4cConversion = true := by decide +kernel

end Tower4c
