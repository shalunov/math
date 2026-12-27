import IU631Bank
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

variable {G κ B W : M.obj} {Z : Real M}
variable {r s t : Γ → N M}

def Job (M : Model.{u}) (G : M.obj) (c cap q bank : N M) :=
  Distinct (lo q) (hi (hi (hi q))) cap →
    Secure M G c (lo q) (lo (hi q)) (lo (hi (hi q))) (hi (hi (hi q))) bank
def Batch (M : Model.{u}) (G : M.obj) (c cap bound bank : N M) :=
  c ≤ lo bank ∧ ∀ q, q < bound → Job M G c cap q bank

theorem distinctD (hi : Num A i) (hj : Num A j) (hk : Num A k) :
    D A (fun a => Distinct (i a) (j a) (k a)) := by
  unfold Distinct address
  wordsM

theorem secureD (G : M.obj) (hi : Num A i) (hj : Num A j) (hk : Num A k)
    (hr : Num A r) (hs : Num A s) (ht : Num A t) :
    D A (fun a => Secure M G (i a) (j a) (k a) (r a) (s a) (t a)) := by
  unfold Secure interim address cell
  repeat' first | with_reducible apply openAtD | word1

theorem batchD (G : M.obj) (hi : Num A i) (hj : Num A j) (hk : Num A k) (hr : Num A r) :
    D A (fun a => Batch M G (i a) (j a) (k a) (r a)) := by
  unfold Batch Job
  repeat' first | with_reducible apply secureD | with_reducible apply distinctD | word1

theorem batches (joint : Joint M κ B W Z G) (c cap m : N M) :
    ∃ r, Batch M G c cap m r := by
  apply D.ind (r:=fun j => ∃ r, Batch M G c cap j r) _ _ _ m
  · apply D.exN
    exact batchD G (Num.const _) (Num.const _) (Num.norm (V.root M).up) (Num.norm (V.last _))
  · exact ⟨cp c 0,by rw [lo_cp]; exact IU823FO.refl _,fun i h => (lt0 i h).elim⟩
  · rintro q ⟨r,hr,h⟩
    have step : ∃ t, refines cap r t ∧ Job M G c cap q t := by
      by_cases d : Distinct (lo q) (hi (hi (hi q))) cap
      · obtain ⟨t,f,e⟩ := extendBank joint c (lo (hi q)) (lo (hi (hi q))) d hr
        exact ⟨t,f,fun _ => e⟩
      · exact ⟨r,⟨IU823FO.refl _,fun _ _ _ _ => rfl⟩,fun e => (d e).elim⟩
    obtain ⟨t,f,e⟩ := step
    refine ⟨t,ll hr f.1,?_⟩
    intro v hv
    rcases ltS.mp hv with rfl|l
    · exact e
    · exact fun d => persist d f (h v l d)

/-- At most the two labels 0,1 can enter a row. Every position, earlier
bit assignment and current label assignment has a bounded job number. -/
def count (n c : N M) := S (cp n (cp n (cp (largest (cp n c)) (largest (S n)))))
def banks (M : Model.{u}) (G : M.obj) (n c : N M) :=
  least (Batch M G c (cp n 1) (count n c))

theorem largestNum (h : Num A i) : Num A (fun a => largest (i a)) :=
  h.tab (r:=fun _ _ => 1) (Num.const _)

theorem countNum (hi : Num A i) (hj : Num A j) :
    Num A (fun a => count (i a) (j a)) :=
  (hi.cp (hi.cp ((largestNum (hi.cp hj)).cp (largestNum hi.s)))).s

theorem banksStep (M : Model.{u}) (G : M.obj) : Step (banks M G) := by
  intro Γ A i j u v
  apply leastNum (P:=fun a => Batch M G (j a) (cp (i a) 1) (count (i a) (j a)))
  exact batchD G v.up (u.up.cp (Num.const 1)) (countNum u.up v.up) (Num.norm (V.last _))

theorem banksSpec (joint : Joint M κ B W Z G) (n c : N M) :
    Batch M G c (cp n 1) (count n c) (banks M G n c) :=
  leastSpec (P:=Batch M G c (cp n 1) (count n c))
    (batchD _ (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))
    (batches joint _ _ _)

theorem secureAt (joint : Joint M κ B W Z G) {n c p j old w : N M}
    (hp : p ≤ n) (hj : j ≤ n) (ho : old ≤ largest (cp n c)) (hw : w ≤ largest (S n))
    (d : Distinct p w (cp n 1)) :
    Secure M G c p j old w (banks M G n c) := by
  have z := (banksSpec joint n c).2 (cp p (cp j (cp old w)))
    (ltS.mpr (cpMono hp (cpMono hj (cpMono ho hw))))
  unfold Job at z
  simp only [lo_cp,hi_cp] at z
  exact z d

end IU631FO
