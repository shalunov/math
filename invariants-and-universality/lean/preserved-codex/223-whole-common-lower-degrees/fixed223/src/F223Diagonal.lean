import F223Perfect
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

variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}

def avoidStep (P : Real M → Prop) (B : M.obj) (i w : N M) := minim (Avoid P B i w)
theorem avoid_step (d : Region M P) (B : M.obj) : Step (avoidStep P B) :=
  fun {_} {_} {i j} a b =>
    minD (P:=fun t => Avoid P B (i t) (j t)) (avoidD d B a.up b.up (Num.norm (V.last _)))

theorem avoid_trace (d : Region M P) (u : ∃ r, P r) (h : crowdedFiber P) (B : M.obj) :
    ∃ f : Fn M, Inside f ∧
      (∀ i, i ≤ lo (f i) ∧ ∃ r, P r ∧ InCyl r (f i)) ∧ ∀ i, Avoid P B i (f i) (f (S i)) := by
  obtain ⟨r,l⟩ := u
  let g := avoidStep P B
  let f := iter (Cyl r 0) g
  have a : Step g := avoid_step d B
  have t : Inside f := graph_exists (Num.iter (s:=fun _ => g) (Num.const _)
    (Num.norm (V.root M)) (a (Num.norm (V.last (base M))).up (Num.norm (V.last _))))
  have b (i) (v : ∃ r, P r ∧ InCyl r (f i)) : Avoid P B i (f i) (f (S i)) := by
    have k : LocalPred M (Avoid P B i (f i)) := avoidD d B (Num.const i) (Num.const _)
    have y : f (S i) = g i (f i) := iter_succ _ a _
    rw [y]
    exact (min_spec k (avoid_exists h v i)).1
  have e (i) : i ≤ lo (f i) ∧ ∃ r, P r ∧ InCyl r (f i) := by
    apply D.ind (r:=fun i => i ≤ lo (f i) ∧ ∃ r, P r ∧ InCyl r (f i)) _ _ _ i
    · let j := Num.norm (V.root M)
      let k := (FnV.fixed t).call j
      let s := RV.view (V.last (base M))
      exact (j.le k.lo).and (D.exR ((d s).and (inCylD s k.up)))
    · exact ⟨zle _,r,l,by rw [show f 0 = Cyl r 0 from iter_zero _ a]; exact own _ _⟩
    intro j z
    have k := b j z.2
    exact ⟨Sle.mpr (llt z.1 k.1),k.2.2.1⟩
  exact ⟨f,t,e,fun i => b i (e i).2⟩

theorem cylinders_down {f : Fn M} (v : Inside f)
    (h : ∀ i r, InCyl r (f (S i)) → InCyl r (f i)) (e : m ≤ n) :
    ∀ r, InCyl r (f n) → InCyl r (f m) := by
  apply D.ind (r:=fun i => m ≤ i → ∀ r, InCyl r (f i) → InCyl r (f m)) _ _ _ n e
  · let i := Num.norm (V.root M)
    let r := RV.view (V.last (base M))
    exact ((Num.const m).le i).imp (allR ((inCylD r ((FnV.fixed v).call i.up)).imp
      (inCylD r (Num.const _))))
  · intro l r u
    rw [anti l (zle _)]
    exact u
  intro i b l r u
  exact l.elim (fun z => z.symm ▸ u) (fun z => b (ltS.mp z) r (h i r u))

theorem diagonal (d : Region M P) (u : ∃ r, P r) (h : crowdedFiber P) (B : M.obj) :
    ∃ r, (∀ n, ∃ s, P s ∧ Agree r s n) ∧ ∀ j : N M, r ≠ IU222FO.row M B j.v := by
  obtain ⟨f,t,e,g⟩ := avoid_trace d u h B
  have z {i j} (l : i ≤ j) := cylinders_down t (fun i => (g i).2.1) l
  let F := fun i r => ∃ s : Real M, InCyl s (f i) ∧ Agree r s i
  have b : ChoiceDef M F := by
    intro Γ A i r a c
    apply D.exR
    let s := RV.view (V.last A)
    exact (inCylD s ((FnV.fixed t).call a.up)).and (agreeD c.up s a.up)
  have a : AntitoneR F := by
    rintro i j l r ⟨s,p,w⟩
    exact ⟨s,z l s p,w.mono l⟩
  have l : ∀ i, Local i (F i) := by
    rintro i r s c ⟨v,p,w⟩
    exact ⟨v,p,fun j q => (c j q).symm.trans (w j q)⟩
  obtain ⟨r,p⟩ := nested b a l (fun i => ⟨unword (f i),_,unword_cyl _,fun _ _ => rfl⟩)
  have all (i) : InCyl r (f i) := by
    obtain ⟨s,j,w⟩ := p (plus i (lo (f i)))
    exact (z (leP _ _) s j).transfer (rev (w.mono (leQ _ _)))
  refine ⟨r,fun n => ?_,fun j k => (g j).2.2.2 (k ▸ all (S j))⟩
  obtain ⟨s,y,t⟩ := (e n).2
  exact ⟨s,y,((all n).same t).mono (e n).1⟩

end IU223FO.Fixed
