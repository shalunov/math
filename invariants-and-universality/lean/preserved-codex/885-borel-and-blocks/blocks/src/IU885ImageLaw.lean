import IU885Diffuse

/-! Closure under actual internal RK maps. This applies to the fair-coin
quotient law itself as well as to every other represented ultrafilter. -/
namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind Transfer
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {Q W V F H K μ p ρ r : M}

def PushOn (Q W V F : M) := MapOn F Q Q ∧
  ∀ A B, Sub A Q → IU845.Pre Q F A B → (A ∈ₘ V ↔ B ∈ₘ W)

def Pulled (F H K : M) :=
  ∀ r x y, r ∈ₘ power ωₘ → edge F x y → (edge K r x ↔ edge H r y)

theorem pull_test (g : MapOn F Q Q) (H : M) :
    ∃ K, IU845.Relation (power ωₘ) Q K ∧ Pulled F H K := by
  obtain ⟨K,t⟩ := separation (prod (power ωₘ) Q)
    (fun z => ∃ r x y, IsOP r x z ∧ edge F x y ∧ edge H r y) (by iu884_formula)
  refine ⟨K,fun _ k => (prod_spec _ _ _).mp ((t _).mp k).1,fun r x y hr e => ?_⟩
  rw [edge_iff,t,op_mem]
  refine ⟨?_,fun l => ⟨⟨hr,(g.val e).1⟩,r,x,y,op_spec.mpr rfl,e,l⟩⟩
  rintro ⟨_,a,b,c,p,k,l⟩
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp p)
  exact g.2.2 _ _ _ k e ▸ l

theorem PushOn.rows (g : PushOn Q W V F) (u : Pulled F H K) (a : r ∈ₘ power ωₘ) :
    IU845.InRows Q W K r ↔ IU845.InRows Q V H r := by
  obtain ⟨A,h⟩ := separation Q (edge H r) (by iu884_formula)
  obtain ⟨B,k⟩ := separation Q (edge K r) (by iu884_formula)
  have l : IU845.Pre Q F A B := by
    intro x
    refine (k x).trans ⟨?_,?_⟩
    · rintro ⟨t,m⟩
      obtain ⟨y,e⟩ := g.1.2.1 _ t
      exact ⟨t,y,e,(h _).mpr ⟨(g.1.val e).2,(u _ _ _ a e).mp m⟩⟩
    · rintro ⟨t,y,e,j⟩
      exact ⟨t,(u _ _ _ a e).mpr ((h _).mp j).2⟩
  have b := g.2 A B (fun _ t => ((h _).mp t).1) l
  constructor
  · rintro ⟨C,c,e⟩
    have w : C = B := ZF.ext fun i => (c i).trans (k i).symm
    exact ⟨A,h,b.mpr (w ▸ e)⟩
  · rintro ⟨C,c,e⟩
    have w : C = A := ZF.ext fun i => (c i).trans (h i).symm
    exact ⟨B,k,b.mp (w ▸ e)⟩

theorem PushOn.commutes (g : PushOn Q W V F) (w : Ultra Q W)
    (c : IU845.Commutes ωₘ (power ωₘ) μ ∅ₘ Q W) :
    IU845.Commutes ωₘ (power ωₘ) μ ∅ₘ Q V := by
  intro H _
  obtain ⟨K,k,t⟩ := pull_test g.1 H
  obtain ⟨G,a,j⟩ := c K k
  obtain ⟨A,h⟩ := separation Q (fun y => ∃ x, x ∈ₘ G ∧ edge F x y) (by iu884_formula)
  obtain ⟨B,l⟩ := separation Q (fun x => ∃ y, edge F x y ∧ y ∈ₘ A) (by iu884_formula)
  have s : Sub A Q := fun _ e => ((h _).mp e).1
  have b : G ∈ₘ W → B ∈ₘ W := by
    intro y
    apply w.2.2.2.1 G B y _ (fun _ e => ((l _).mp e).1)
    intro x m
    have p := w.1 _ y _ m
    obtain ⟨z,e⟩ := g.1.2.1 _ p
    exact (l _).mpr ⟨p,z,e,(h _).mpr ⟨(g.1.val e).2,x,m,e⟩⟩
  refine ⟨A,(g.2 A B s l).mpr (b a),fun y v => ?_⟩
  obtain ⟨_,x,m,e⟩ := (h _).mp v
  obtain ⟨T,o,z,f⟩ := j x m
  refine ⟨T,o,z,fun r hr d => f _ hr ?_⟩
  exact fun l' => d (((t _ _ _ hr e).symm.trans l').trans (g.rows t hr))

theorem RepresentativeLaw.push (h : RepresentativeLaw Q p W ρ)
    (s : IU845.Scope ωₘ (power ωₘ) μ ∅ₘ (IU851.Join.full (model M)) Q p)
    (w : Ultra Q W) (v : Ultra Q V) (g : PushOn Q W V F) :
    IU845.Commutes ωₘ (power ωₘ) μ ∅ₘ Q V ∧ ∃ σ, RepresentativeLaw Q p V σ := by
  have u := IU851.Join.ultrafilter (ultra851 w)
  have c := IU845.represented_commutes (IU851.Join.host (model M)) s u
    (IU851.Join.lift_indicator (M:=model M) Q W) ⟨ρ,h.1,h.2.1⟩
  have k := g.commutes w c
  exact ⟨k,represent_commuting s (IU851.Join.ultrafilter (ultra851 v)) k⟩
end InvariantsUniversality.Internal884.Q885
