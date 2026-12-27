import IU631Reductions
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {p n : N M} {G κ B W : M.obj} {X Z : Real M}

def Marked (p n : N M) (x : Real M) :=
  ∀ r, Doubled p r → bit (col x (cp r 0)) n ≠ bit (col x (cp r 1)) n

theorem findStage (t : Split p X) (j : N M) : ∃ n, p ≤ n ∧ j ≤ n ∧ Marked p n X := by
  by_cases e : ∃ r, Doubled p r
  · obtain ⟨r,d⟩ := e
    have ne := t r d
    unfold Tail at ne
    have f : ∃ n, cp p j ≤ n ∧ bit (col X (cp r 0)) n ≠ bit (col X (cp r 1)) n := by
      apply Classical.byContradiction
      intro h
      exact ne ⟨cp p j,fun n hn => Classical.byContradiction fun k => h ⟨_,hn,k⟩⟩
    obtain ⟨n,hn,m⟩ := f
    exact ⟨n,ll (cpL _ _) hn,ll (cpR _ _) hn,fun u g => by rwa [oneDouble g d]⟩
  · exact ⟨cp p j,cpL _ _,cpR _ _,fun r d => (e ⟨r,d⟩).elim⟩

def current (x : Real M) (n s : N M) := bit (col x s) n
def branches (x : Real M) (n : N M) := tab (S n) (current x n)
theorem branchIn (x : Real M) (n : N M) : Inside (current x n) :=
  graph_exists (bitNum (colV (RV.const x) (Num.norm (V.root M))) (Num.const n))
theorem branchRead {s : N M} (h : s ≤ n) (x : Real M) :
    address (branches x n) s = cp (lo s) (bit (col x s) n) := by
  rw [address,branches,look_tab (branchIn _ _) (ltS.mpr h),current,bit_bool]

theorem usedLe (a : Chart p) {s : N M} (u : Used p s) : s ≤ p :=
  ll (usedBound u) (.inl a.1.symm)

theorem addrDistinct (a : Chart p) (b : p ≤ n) (m : Marked p n X) :
    Distinct p (branches X n) (cp n 1) := by
  have sn (s : N M) (u : Used p s) := ll (usedLe a u) b
  constructor
  · intro s u
    rw [branchRead (sn s u)]
    have l : lo s ≤ s := ll (cpL (lo s) (hi s)) (.inl (a.2.2 s u).1.1.symm)
    exact cpMono (ll l (sn s u)) (oneBound _ _)
  · intro s t u v e
    rw [branchRead (sn s u),branchRead (sn t v)] at e
    obtain ⟨same,k⟩ := cp_inj e
    obtain ⟨hs,bs⟩ := (a.2.2 _ u).1
    obtain ⟨ht,bt⟩ := (a.2.2 _ v).1
    rw [same] at hs
    rcases bs with l|l <;> rcases bt with r|r <;> rw [l] at hs <;> rw [r] at ht
    · exact hs.trans ht.symm
    · exact (m _ ⟨hs ▸ u,ht ▸ v⟩ (by rw [hs] at k; rw [ht,lo_cp] at k; exact k)).elim
    · exact (m _ ⟨ht ▸ v,hs ▸ u⟩ (by rw [hs] at k; rw [ht,lo_cp] at k; exact k.symm)).elim
    · exact hs.trans ht.symm

theorem tested (joint : Joint M κ B W Z G) (a : Chart p) (x : Real M)
    (t : Split p x) (j : N M) : OpenAt M G p j (images M G x) := by
  obtain ⟨n,np,nj,m⟩ := findStage t j
  let c := lo (stages M G n)
  let y := images M G x
  have k := secureAt joint (c:=c) np nj
    (tabBound (bitIn y) (oneBound _) (cp n c))
    (tabBound (branchIn x n) (fun s => oneBound _ _) (S n))
    (addrDistinct a np m)
  apply k
  intro s hs i l
  have le := ll (usedLe a hs) np
  unfold interim
  split
  next e =>
    rw [look_tab (bitIn y) (cpBound le e),bit_bool]
  next e =>
    have lower : c ≤ i := (total _ _).resolve_right e
    rw [imagesAt,readRow,atRow,bankRead joint lower l,lo_cp,runCell,hi_cp,
      ite_eq_right (sn _),pred_s,← branchRead le x]
    rfl

theorem noMixed (joint : Joint M κ B W Z G) (p : N M) (x : Real M) (t : Split p x) :
    ¬ Common M κ B W p Z (images M G x) := by
  intro h
  obtain ⟨T,_,test,avoid⟩ := joint p
  have chart : Chart p := by obtain ⟨_,_,_,r⟩ := h; exact r.1.1
  exact avoid _ h (fun j => (test j _).mp (tested joint chart x t j))

theorem rowsGraph (M : Model.{u}) (G : M.obj) :
    ∃ g, ∀ t, M.mem t g ↔ ∃ (j : N M) (x : Real M),
      t = M.ordered (M.ordered j.v x.v) (row M G j x).v := by
  let C := M.power M.omega
  let P := fun t => ∃ (j : N M) (x : Real M),
      t = M.ordered (M.ordered j.v x.v) (row M G j x).v
  have d : D (base M) P := by
    unfold P
    repeat' first | with_reducible apply rowV | word1
  obtain ⟨g,e⟩ := sep (bound M (bound M M.omega C) C) d
  refine ⟨g,fun t => (e _).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  obtain ⟨j,x,rfl⟩ := u
  exact insidePair (insidePair j.ok ((M.power_spec _ _).mpr x.sub))
    ((M.power_spec _ _).mpr (row M G j x).sub)

end IU631FO
