import F223Inverse
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
open IU225.PackedProgram IU225.FiniteCert
variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

/-- Finite lexicographic minimization, with all quantifiers in the
model. No global ordering of the reals is used. -/
def Best (P : Real M → Prop) (n : N M) (r : Real M) :=
  ∀ i, i < n → ∀ s, P s → Agree r s i → bit s i = 0 → bit r i = 0

theorem bestD {i : Γ → N M} {r : Γ → Real M} (d : Region M P) (k : Num A i)
    (h : RV A r) : D A (fun t => Best P (i t) (r t)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  apply (j.lt k.up).imp
  apply allR
  let s := RV.view (V.last A.up)
  exact (d s).imp ((agreeD h.up.up s j.up).imp
    (((bitD s j.up).eq (Num.const _)).imp ((bitD h.up.up j.up).eq (Num.const _))))

theorem finite_best (d : Region M P) (u : ∃ r, P r) (n : N M) :
    ∃ r, P r ∧ Best P n r := by
  apply D.ind (r:=fun n => ∃ r, P r ∧ Best P n r) _ _ _ n
  · apply D.exR
    let s := RV.view (V.last (base M))
    exact (d s).and (bestD d (Num.norm (V.root M)).up s)
  · obtain ⟨r,h⟩ := u
    exact ⟨r,h,fun i l => (lt0 i l).elim⟩
  rintro i ⟨r,h,b⟩
  by_cases z : ∃ s, P s ∧ Agree r s i ∧ bit s i = 0
  · obtain ⟨s,p,a,k⟩ := z
    refine ⟨s,p,fun j l y q e g => ?_⟩
    rcases ltS.mp l with rfl|t
    · exact k
    exact (a j t).symm.trans (b j t y q (fun u v => (a u (trans v t)).trans (e u v)) g)
  refine ⟨r,h,fun j l y q e g => ?_⟩
  rcases ltS.mp l with rfl|t
  · exact (z ⟨y,q,e,g⟩).elim
  exact b j t y q e g

def LexMin (P : Real M → Prop) (r : Real M) := P r ∧ ∀ n, Best P n r

theorem lex_unique (a : LexMin P r₀) (b : LexMin P r₁) : r₀ = r₁ := by
  apply Real.by_bit
  intro i
  apply byContradiction
  intro u
  obtain ⟨j,n,t⟩ := Machine.least (P:=fun j => ¬bit r₀ j = bit r₁ j)
    ((bitD (RV.const _) (Num.norm (V.root M))).eq
      (bitD (RV.const _) (Num.norm (V.root M)))).neg ⟨i,u⟩
  have q : Agree r₀ r₁ j := fun k h => not_not.mp (t k h)
  apply n
  rcases bit_cases r₀ j with z|z
  · exact z.trans (b.2 _ _ (next _) _ a.1 (rev q) z).symm
  rcases bit_cases r₁ j with k|k
  · exact (a.2 _ _ (next _) _ b.1 q k).trans k.symm
  exact z.trans k.symm

theorem compact_leader (d : Region M P) (u : ∃ r, P r)
    (h : ∀ r, (∀ n, ∃ s, P s ∧ Agree r s n) → P r) : ∃ r, LexMin P r := by
  let L := fun n r => ∃ s, P s ∧ Agree r s n ∧ Best P n s
  have a : ChoiceDef M L := by
    intro Γ A i x j g
    apply D.exR
    let s := RV.view (V.last A)
    exact (d s).and ((agreeD g.up s j.up).and (bestD d j.up s))
  have b : AntitoneR L := by
    rintro i j l r ⟨s,p,c,t⟩
    exact ⟨s,p,c.mono l,fun k g => t k (tll g l)⟩
  have c (n) : Local n (L n) := by
    rintro r s g ⟨y,p,e,t⟩
    exact ⟨y,p,fun i l => (g i l).symm.trans (e i l),t⟩
  obtain ⟨r,v⟩ := nested a b c (fun n => by
    obtain ⟨r,p,g⟩ := finite_best d u n
    exact ⟨r,r,p,fun _ _ => rfl,g⟩)
  refine ⟨r,h r ?_,fun n i l s p e g => ?_⟩
  · intro n
    obtain ⟨y,p,z,_⟩ := v n
    exact ⟨y,p,z⟩
  obtain ⟨y,_,z,t⟩ := v n
  exact (z i l).trans (t i l s p (fun j u => (z j (trans u l)).symm.trans (e j u)) g)

end IU223FO.Fixed
