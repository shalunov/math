import IU822Carrier
import IU822RealizeDegree
import IU822RealizePayoffs

namespace IU822Internal
open FirstOrder FirstOrder.Language
universe u
variable {M : Type u} [L.Structure M]

def coneRow (A r : M) : Prop :=
  ∃ b, binary b ∧ ∀ d, degree d → above d b → row A r d

def coneTest (A H : M) : Prop :=
  ∀ r, mem r H ↔ binary r ∧ coneRow A r

def good (A H c r : M) : Prop :=
  ∀ d, degree d → aboveJoin d c r → (row A r d ↔ mem r H)

def goodDomain (A H c E : M) : Prop :=
  ∀ r, mem r E ↔ binary r ∧ good A H c r

def bitRead (z i b : M) : Prop :=
  nat i ∧ bit b ∧ ∃ a, app z i a ∧ (zero b ↔ zero a)

def decode (z x : M) : Prop :=
  binary x ∧ ∀ i b, app x i b ↔ bitRead z i b

def sectionWin (A r z : M) : Prop :=
  ∃ x d, decode z x ∧ degreeOf d x ∧ row A r d

def winsI (A r s : M) : Prop :=
  ∀ z, baire z → followsI z s → sectionWin A r z

def winsII (A r s : M) : Prop :=
  ∀ z, baire z → followsII z s → ¬ sectionWin A r z

def winner (A r s : M) : Prop := strategy s ∧ (winsI A r s ∨ winsII A r s)

end IU822Internal

namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]


theorem dconeRow (A r : α) :
    Expressible (M := M) (fun valuation => coneRow (valuation A) (valuation r)) :=
  dex (dand (dbinary (.inr ())) (dall (dimp (ddegree (.inr ())) (dimp (dabove (.inr ()) (.inl (.inr ()))) (drow (.inl (.inl A)) (.inl (.inl r)) (.inr ()))))))

theorem dconeTest (A H : α) :
    Expressible (M := M) (fun valuation => coneTest (valuation A) (valuation H)) :=
  dall (diff (dmem (.inr ()) (.inl H)) (dand (dbinary (.inr ())) (dconeRow (.inl A) (.inr ()))))

theorem dgood (A H c r : α) :
    Expressible (M := M) (fun valuation => good (valuation A) (valuation H) (valuation c) (valuation r)) :=
  dall (dimp (ddegree (.inr ())) (dimp (daboveJoin (.inr ()) (.inl c) (.inl r)) (diff (drow (.inl A) (.inl r) (.inr ())) (dmem (.inl r) (.inl H)))))

theorem dgoodDomain (A H c E : α) :
    Expressible (M := M) (fun valuation => goodDomain (valuation A) (valuation H) (valuation c) (valuation E)) :=
  dall (diff (dmem (.inr ()) (.inl E)) (dand (dbinary (.inr ())) (dgood (.inl A) (.inl H) (.inl c) (.inr ()))))

theorem dbitRead (z i b : α) :
    Expressible (M := M) (fun valuation => bitRead (valuation z) (valuation i) (valuation b)) :=
  dand (dnat i) (dand (dbit b) (dex (dand (dapp (.inl z) (.inl i) (.inr ())) (diff (dzero (.inl b)) (dzero (.inr ()))))))

theorem ddecode (z x : α) :
    Expressible (M := M) (fun valuation => decode (valuation z) (valuation x)) :=
  dand (dbinary x) (dall (dall (diff (dapp (.inl (.inl x)) (.inl (.inr ())) (.inr ())) (dbitRead (.inl (.inl z)) (.inl (.inr ())) (.inr ())))))

theorem dsectionWin (A r z : α) :
    Expressible (M := M) (fun valuation => sectionWin (valuation A) (valuation r) (valuation z)) :=
  dex (dex (dand (ddecode (.inl (.inl z)) (.inl (.inr ()))) (dand (ddegreeOf (.inr ()) (.inl (.inr ()))) (drow (.inl (.inl A)) (.inl (.inl r)) (.inr ())))))

theorem dwinsI (A r s : α) :
    Expressible (M := M) (fun valuation => winsI (valuation A) (valuation r) (valuation s)) :=
  dall (dimp (dbaire (.inr ())) (dimp (dfollowsI (.inr ()) (.inl s)) (dsectionWin (.inl A) (.inl r) (.inr ()))))

theorem dwinsII (A r s : α) :
    Expressible (M := M) (fun valuation => winsII (valuation A) (valuation r) (valuation s)) :=
  dall (dimp (dbaire (.inr ())) (dimp (dfollowsII (.inr ()) (.inl s)) (dnot (dsectionWin (.inl A) (.inl r) (.inr ())))))

theorem dwinner (A r s : α) :
    Expressible (M := M) (fun valuation => winner (valuation A) (valuation r) (valuation s)) :=
  dand (dstrategy s) (dor (dwinsI A r s) (dwinsII A r s))

end IU822Internal.Code

