import IU822Diagonal
import IU822Borel
import IU822Bank

/-!
Two natural-move payoffs used only for §8.2.2. Both play spaces are the
internal Baire space. All records, words and codes are membership objects.
-/
namespace IU822Internal
open Oracle StrategyCoding DiagProb
universe u
variable {M : Type u} [L.Structure M]

def shortBits (p n : M) : Prop :=
  history p n ∧ ∀ i b, app p i b → bit b

def longer (p m q n : M) : Prop :=
  mem m n ∧ ∀ i, mem i m → ∀ b, app p i b ↔ app q i b

/-- Both players may play the code of a strictly longer prefix.
The extra bit attached to the even player's move has no effect. -/
def blockAt (z i p n b : M) : Prop :=
  shortBits p n ∧ mem i n ∧ bit b ∧ ∃ k q, enc p k ∧ pairCode k b q ∧ app z i q

def blockLegal (z i : M) : Prop :=
  ∃ p n b, blockAt z i p n b ∧
    ∀ j, nat j → succ j i → ∃ u m a, blockAt z j u m a ∧ longer u m p n

def writes (z r w : M) : Prop :=
  binary r ∧ binary w ∧
  (∀ i, nat i → ∃ p n b, blockAt z i p n b ∧ prefixOf r p n) ∧
    ∀ k, nat k → ∃ e i p n b, add k k e ∧ succ e i ∧ blockAt z i p n b ∧ app w k b

def firstIllegalII (z : M) : Prop :=
  ∃ k e i, add k k e ∧ succ e i ∧ (∀ j, mem j i → blockLegal z j) ∧ ¬ blockLegal z i

def categoryI (A z : M) : Prop :=
  firstIllegalII z ∨ ((∀ i, nat i → blockLegal z i) ∧
    ¬ ∃ r w, writes z r w ∧ winningCode A r w)

/-- A clopen ban is presented by an internally finite list of codes of
basic cylinders. Each entry is an encoded history. -/
def hits (q x : M) : Prop :=
  ∃ t l i k p n, enc t q ∧ history t l ∧ mem i l ∧ app t i k ∧
    enc p k ∧ prefixOf x p n

def banCode (q B : M) : Prop :=
  openCantor B ∧ closedCantor B ∧ ∀ x, mem x B ↔ binary x ∧ hits q x

/-- β is the internal sequence of upper budget cuts. An invalid or
over-budget move has the effect of the empty ban. -/
def excludedAt (μ β z r n : M) : Prop :=
  ∃ e i q B v u, add n n e ∧ succ e i ∧ app z i q ∧ banCode q B ∧
    app μ B v ∧ app β n u ∧ sub v u ∧ mem r B

def writesPair (z r w : M) : Prop :=
  binary r ∧ binary w ∧ ∀ n, nat n → ∃ e q a b,
    add n n e ∧ app z e q ∧ pairCode a b q ∧ app r n a ∧ app w n b

def measureI (A μ β P z : M) : Prop :=
  ∃ r w, writesPair z r w ∧ mem r P ∧ winningCode A r w ∧
    ∀ n, nat n → ¬excludedAt μ β z r n

end IU822Internal


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb

theorem dshortBits (p n : α) :
    Expressible (M := M) (fun valuation => shortBits (valuation p) (valuation n)) :=
  dand (dhistory p n) (dall (dall (dimp (dapp (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dbit (.inr ())))))

theorem dlonger (p m q n : α) :
    Expressible (M := M) (fun valuation => longer (valuation p) (valuation m) (valuation q) (valuation n)) :=
  dand (dmem m n) (dall (dimp (dmem (.inr ()) (.inl m)) (dall (diff (dapp (.inl (.inl p)) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl q)) (.inl (.inr ())) (.inr ()))))))

theorem dblockAt (z i p n b : α) :
    Expressible (M := M) (fun valuation => blockAt (valuation z) (valuation i) (valuation p) (valuation n) (valuation b)) :=
  dand (dshortBits p n) (dand (dmem i n) (dand (dbit b) (dex (dex (dand (denc (.inl (.inl p)) (.inl (.inr ()))) (dand (dpairCode (.inl (.inr ())) (.inl (.inl b)) (.inr ())) (dapp (.inl (.inl z)) (.inl (.inl i)) (.inr ()))))))))

theorem dblockLegal (z i : α) :
    Expressible (M := M) (fun valuation => blockLegal (valuation z) (valuation i)) :=
  dex (dex (dex (dand (dblockAt (.inl (.inl (.inl z))) (.inl (.inl (.inl i))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dall (dimp (dnat (.inr ())) (dimp (dsucc (.inr ()) (.inl (.inl (.inl (.inl i))))) (dex (dex (dex (dand (dblockAt (.inl (.inl (.inl (.inl (.inl (.inl (.inl z))))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dlonger (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inl (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))))))))))))))

theorem dwrites (z r w : α) :
    Expressible (M := M) (fun valuation => writes (valuation z) (valuation r) (valuation w)) :=
  dand (dbinary r) (dand (dbinary w) (dand (dall (dimp (dnat (.inr ())) (dex (dex (dex (dand (dblockAt (.inl (.inl (.inl (.inl z)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dprefixOf (.inl (.inl (.inl (.inl r)))) (.inl (.inl (.inr ()))) (.inl (.inr ()))))))))) (dall (dimp (dnat (.inr ())) (dex (dex (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dblockAt (.inl (.inl (.inl (.inl (.inl (.inl z)))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dapp (.inl (.inl (.inl (.inl (.inl (.inl w)))))) (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inr ()))))))))))))))

theorem dfirstIllegalII (z : α) :
    Expressible (M := M) (fun valuation => firstIllegalII (valuation z)) :=
  dex (dex (dex (dand (dadd (.inl (.inl (.inr ()))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dsucc (.inl (.inr ())) (.inr ())) (dand (dall (dimp (dmem (.inr ()) (.inl (.inr ()))) (dblockLegal (.inl (.inl (.inl (.inl z)))) (.inr ())))) (dnot (dblockLegal (.inl (.inl (.inl z))) (.inr ()))))))))

theorem dcategoryI (A z : α) :
    Expressible (M := M) (fun valuation => categoryI (valuation A) (valuation z)) :=
  dor (dfirstIllegalII z) (dand (dall (dimp (dnat (.inr ())) (dblockLegal (.inl z) (.inr ())))) (dnot (dex (dex (dand (dwrites (.inl (.inl z)) (.inl (.inr ())) (.inr ())) (dwinningCode (.inl (.inl A)) (.inl (.inr ())) (.inr ())))))))

theorem dhits (q x : α) :
    Expressible (M := M) (fun valuation => hits (valuation q) (valuation x)) :=
  dex (dex (dex (dex (dex (dex (dand (denc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inl (.inl q))))))) (dand (dhistory (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dmem (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (denc (.inl (.inr ())) (.inl (.inl (.inr ())))) (dprefixOf (.inl (.inl (.inl (.inl (.inl (.inl x)))))) (.inl (.inr ())) (.inr ()))))))))))))

theorem dbanCode (q B : α) :
    Expressible (M := M) (fun valuation => banCode (valuation q) (valuation B)) :=
  dand (dopenCantor B) (dand (dclosedCantor B) (dall (diff (dmem (.inr ()) (.inl B)) (dand (dbinary (.inr ())) (dhits (.inl q) (.inr ()))))))

theorem dexcludedAt (μ β z r n : α) :
    Expressible (M := M) (fun valuation => excludedAt (valuation μ) (valuation β) (valuation z) (valuation r) (valuation n)) :=
  dex (dex (dex (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inl (.inl (.inl n)))))) (.inl (.inl (.inl (.inl (.inl (.inl n)))))) (.inl (.inl (.inl (.inl (.inl (.inr ()))))))) (dand (dsucc (.inl (.inl (.inl (.inl (.inl (.inr ())))))) (.inl (.inl (.inl (.inl (.inr ())))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl z)))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dbanCode (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl μ)))))) (.inl (.inl (.inr ()))) (.inl (.inr ()))) (dand (dapp (.inl (.inl (.inl (.inl (.inl (.inl β)))))) (.inl (.inl (.inl (.inl (.inl (.inl n)))))) (.inr ())) (dand (dsub (.inl (.inr ())) (.inr ())) (dmem (.inl (.inl (.inl (.inl (.inl (.inl r)))))) (.inl (.inl (.inr ()))))))))))))))))

theorem dwritesPair (z r w : α) :
    Expressible (M := M) (fun valuation => writesPair (valuation z) (valuation r) (valuation w)) :=
  dand (dbinary r) (dand (dbinary w) (dall (dimp (dnat (.inr ())) (dex (dex (dex (dex (dand (dadd (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inl (.inl (.inr ()))))) (dand (dapp (.inl (.inl (.inl (.inl (.inl z))))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ())))) (dand (dpairCode (.inl (.inr ())) (.inr ()) (.inl (.inl (.inr ())))) (dand (dapp (.inl (.inl (.inl (.inl (.inl r))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inl (.inr ()))) (dapp (.inl (.inl (.inl (.inl (.inl w))))) (.inl (.inl (.inl (.inl (.inr ()))))) (.inr ())))))))))))))

theorem dmeasureI (A μ β P z : α) :
    Expressible (M := M) (fun valuation => measureI (valuation A) (valuation μ) (valuation β) (valuation P) (valuation z)) :=
  dex (dex (dand (dwritesPair (.inl (.inl z)) (.inl (.inr ())) (.inr ())) (dand (dmem (.inl (.inr ())) (.inl (.inl P))) (dand (dwinningCode (.inl (.inl A)) (.inl (.inr ())) (.inr ())) (dall (dimp (dnat (.inr ())) (dnot (dexcludedAt (.inl (.inl (.inl μ))) (.inl (.inl (.inl β))) (.inl (.inl (.inl z))) (.inl (.inl (.inr ()))) (.inr ())))))))))

end IU822Internal.Code

namespace IU822Internal
open Code FirstOrder FirstOrder.Language
universe u
variable {M : Type u} [L.Structure M]

/-- Realization through the actual internally separated set and the actual
all-payoff AD hypothesis, specialized below to the two record games. -/
private theorem determine (h : M ⊨ zf) (had : internalAD M) {V : Set M}
    (hd : (Set.univ : Set M).Definable₁ L V) :
    ∃ P s : M, (∀ z, mem z P ↔ baire z ∧ z ∈ V) ∧ strategy s ∧
      ((∀ z, baire z → followsI z s → z ∈ V) ∨
       (∀ z, baire z → followsII z s → z ∉ V)) := by
  obtain ⟨B,hB⟩ := zf_baireCarrier h
  obtain ⟨P,hP⟩ := zf_separation h B hd
  have eq : ∀ z, mem z P ↔ baire z ∧ z ∈ V :=
    fun z => (hP z).trans (and_congr (hB z) Iff.rfl)
  obtain ⟨s,hs,hw⟩ := had P (fun z hz => ((eq z).mp hz).1)
  refine ⟨P,s,eq,hs,?_⟩
  rcases hw with hi | hii
  · exact .inl fun z hz hf => ((eq z).mp (hi z hz hf)).2
  · exact .inr fun z hz hf hv => hii z hz hf ((eq z).mpr ⟨hz,hv⟩)

theorem ad_categoryGame (h : M ⊨ zf) (had : internalAD M) (A : M) :
    ∃ P s, (∀ z, mem z P ↔ baire z ∧ categoryI A z) ∧ strategy s ∧
      ((∀ z, baire z → followsI z s → categoryI A z) ∨
       (∀ z, baire z → followsII z s → ¬ categoryI A z)) := by
  refine determine h had (V := {z | categoryI A z}) ?_
  exact parameters (M := M) (n := 1) (k := 1)
    (dcategoryI (α := Fin 1 ⊕ Fin 1) (.inl 0) (.inr 0)) ![A]

theorem ad_measureGame (h : M ⊨ zf) (had : internalAD M) (A μ β P : M) :
    ∃ T s, (∀ z, mem z T ↔ baire z ∧ measureI A μ β P z) ∧ strategy s ∧
      ((∀ z, baire z → followsI z s → measureI A μ β P z) ∨
       (∀ z, baire z → followsII z s → ¬ measureI A μ β P z)) := by
  refine determine h had (V := {z | measureI A μ β P z}) ?_
  exact parameters (M := M) (n := 4) (k := 1)
    (dmeasureI (α := Fin 4 ⊕ Fin 1) (.inl 0) (.inl 1) (.inl 2) (.inl 3) (.inr 0)) ![A,μ,β,P]

end IU822Internal
