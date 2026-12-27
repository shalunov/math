import IUActualSurvivalReading
import IUActualSurvivalBlockTest
import IUActualSurvivalDiagramTest

/-! All candidate checks quantify only over sets. The pairwise
elementary and indiscernibility conditions are checked on set cuts. -/
noncomputable section
namespace IU.CardinalFoundation.Survival
namespace Ambient
open FirstOrder FirstOrder.Language Relative Inside CutTemplate Mark IUActualGroundForcing
open scoped Ordinal
universe u

variable {I J : Type}
attribute [local instance] structureOnX

variable {C : ∀ W : World.{u}, Val I W → ZFSet.{u} → Prop}

theorem World.base (W : World.{u}) : GroundBase W.X := by
  rcases W.cover with h|⟨b,_⟩
  · constructor
    · intro x y hx hy
      obtain ⟨V,sub,l,r,_⟩ := h hx hy
      exact sub (V.arena.base.upair l r)
    · exact fun _ => W.big
    · intro x y hx hy
      obtain ⟨V,sub,l,r,_⟩ := h hx hy
      exact sub (V.arena.base.prod l r)
  · exact b

def World.frame (W : World.{u}) : Frame.World.{u} :=
  ⟨W.X,W.θ,W.tr,W.ord,W.omega_mem,W.base⟩

/-- Extend the point test as a syntactic test to the weaker context.
Only bounded ordinal arguments can occur in a block. -/
theorem DP.blocks (h : ClassTest C) :
    DP (I := I) (fun W v => Blocks W.X W.θ (C W v)) := by
  obtain ⟨φ,hφ⟩ := h (Sum.inl : I → I ⊕ Fin 1) (.inr 0)
  let K (W : Frame.World.{u}) (v : Frame.Val I W) (z : ZFSet.{u}) :=
    ∃ hz : z ∈ W.X, @Formula.Realize language _ (structureOn ∅ W.X) _ φ
      (Sum.elim v fun _ => ⟨z,hz⟩)
  have t : Frame.ClassTest K := by
    intro J ρ i
    refine ⟨φ.relabel (Sum.elim ρ fun _ => i),fun W v => ?_⟩
    let := structureOn ∅ W.X
    rw [Formula.realize_relabel]
    have e : v ∘ Sum.elim ρ (fun _ : Fin 1 => i) =
        Sum.elim (v ∘ ρ) (fun _ => v i) := by funext j; cases j <;> rfl
    rw [e]
    exact ⟨fun r => ⟨(v i).prop,r⟩,fun ⟨_,r⟩ => r⟩
  obtain ⟨ψ,hψ⟩ := Frame.DP.blocks (C := K) @t
  refine ⟨ψ,fun W v => (hψ W.frame v).trans ?_⟩
  have read (z : W.X) : K W.frame v z.val ↔ C W v z.val :=
    ⟨fun ⟨_,e⟩ => (hφ W (Sum.elim v (fun _ => z))).mp e,
      fun e => ⟨z.prop,(hφ W (Sum.elim v (fun _ => z))).mpr e⟩⟩
  constructor
  · intro b a ha d hd
    obtain ⟨f,hf,g,m,s,hs,p⟩ := b a ha d hd
    refine ⟨f,hf,g,m,s,hs,fun i => ?_⟩
    obtain ⟨l,r,k⟩ := p i
    exact ⟨l,r,(read ⟨_,W.index_mem (r.trans hs)⟩).mp k⟩
  · intro b a ha d hd
    obtain ⟨f,hf,g,m,s,hs,p⟩ := b a ha d hd
    refine ⟨f,hf,g,m,s,hs,fun i => ?_⟩
    obtain ⟨l,r,k⟩ := p i
    exact ⟨l,r,(read ⟨_,W.index_mem (r.trans hs)⟩).mpr k⟩

theorem DP.cof (h : ClassTest C) :
    DP (I := I) (fun W v => ∀ a < W.θ, ∃ b < W.θ, a < b ∧ C W v b.toZFSet) := by
  have a := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have b := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have k := h (J := (I ⊕ Fin 1) ⊕ Fin 1) (Sum.inl ∘ Sum.inl) (.inr 0)
  apply ((DP.ordinal a).imp ((DP.ordinal b).and ((a.up.mem b).and k)).ex).all.congr
  intro W v
  constructor
  · intro p i hi
    obtain ⟨j,hj,l,c⟩ := p ⟨_,W.index_mem hi⟩ (ZFSet.isOrdinal_toZFSet _)
    obtain ⟨u,hu,e⟩ := (W.ordinal_iff j).mp hj
    exact ⟨u,hu,Ordinal.toZFSet_mem_toZFSet_iff.mp (e ▸ l),e ▸ c⟩
  · intro p a ha
    obtain ⟨i,hi,e⟩ := (W.ordinal_iff a).mp ha
    obtain ⟨j,hj,l,c⟩ := p i hi
    exact ⟨⟨_,W.index_mem hj⟩,ZFSet.isOrdinal_toZFSet _,
      e.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr l,c⟩

theorem DP.points (P : I) (h : ClassTest C)
    (sup : ∀ W v x, C W v x → ∃ j < W.θ, x = j.toZFSet) :
    DP (I := I) (fun W v => Points W.θ (v P).val (C W v)) := by
  let ρ : I → I ⊕ Fin 4 := Sum.inl
  have test : ClassTest (I := I ⊕ Fin 4) (fun W v => C W (v ∘ ρ)) :=
    fun σ i => h (σ ∘ ρ) i
  have l := DP.stage.{u} (ρ P) (.inr 0) (.inr 2)
  have r := DP.stage.{u} (ρ P) (.inr 1) (.inr 3)
  have ord := (DF.var.{u} (I := I ⊕ Fin 4) (.inr 1)).mem (DF.var (.inr 0))
  have comp := DP.compare (C := fun W v => C W (v ∘ ρ)) (ρ P) (.inr 2) (.inr 3) @test
  have rel := l.imp (r.imp ((h ρ (.inr 0)).imp ((h ρ (.inr 1)).imp (ord.neg.imp comp))))
  apply ((DP.cof (C := C) @h).and rel.alls).congr
  intro W v
  rw [←local_compare_iff W.tr W.num (fun φ => W.code_mem φ) (fun he => W.argument_mem he)
    (W.stages (v P)) W.lim, and_iff_right (sup W v)]
  refine and_congr_right fun _ => ?_
  constructor
  · intro p i j ci cj le
    have a := point_lt (sup W v) ci
    have b := point_lt (sup W v) cj
    exact p ![⟨_,W.index_mem a⟩,⟨_,W.index_mem b⟩,⟨_,W.stages (v P) i a⟩,⟨_,W.stages (v P) j b⟩]
      ⟨i,a,rfl,rfl⟩ ⟨j,b,rfl,rfl⟩ ci cj (fun z => le.not_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp z))
  · rintro p w ⟨i,_,ei,es⟩ ⟨j,_,ej,et⟩ ci cj n
    change C W v (w 0).val at ci
    change C W v (w 1).val at cj
    change (w 1).val ∉ (w 0).val at n
    change Compare W.X (C W v) (v P).val (w 2).val (w 3).val
    change (w 2).val = levels (v P).val i at es
    change (w 3).val = levels (v P).val j at et
    change (w 0).val = i.toZFSet at ei
    change (w 1).val = j.toZFSet at ej
    rw [ej,ei,Ordinal.toZFSet_mem_toZFSet_iff] at n
    rw [es,et]
    exact p i j (ei ▸ ci) (ej ▸ cj) (le_of_not_gt n)


def Reps (C : ZFSet.{u} → Prop) (c b R : ZFSet.{u}) :=
  C c ∧ C b ∧ c ∈ R ∧ ∀ i ∈ R, C i ∧ i ∉ c ∧ i ∈ b ∧ ∃ j ∈ R, i ∈ j

theorem DP.reps (c b R : I) (h : ClassTest C) :
    DP (I := I) (fun W v => Reps (C W v) (v c).val (v b).val (v R).val) := by
  let ρ : I → I ⊕ Fin 1 := Sum.inl
  have a := DF.var.{u} (I := I)
  have i := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have j := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  have later := ((j.mem (a R).up.up).and (i.up.mem j)).ex
  have cut := ((i.mem (a c).up).neg.and ((i.mem (a b).up).and later))
  have every := ((i.mem (a R).up).imp ((h ρ (.inr 0)).and cut)).all
  refine (h id c).and ((h id b).and (((a c).mem (a R)).and ?_))
  apply every.congr
  intro W v
  constructor
  · intro t x hx
    obtain ⟨p,l,u,y,r,s⟩ := t ⟨_,W.tr.mem_trans hx (v R).prop⟩ hx
    exact ⟨p,l,u,y.val,r,s⟩
  · intro t x hx
    obtain ⟨p,l,u,y,r,s⟩ := t x.val hx
    exact ⟨p,l,u,⟨_,W.tr.mem_trans r (v R).prop⟩,r,s⟩

theorem DP.subset (a b : I) :
    DP.{u} (I := I) (fun _ v => (v a).val ⊆ (v b).val) := by
  have i := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  apply ((i.mem (DF.var (.inl a))).imp (i.mem (DF.var (.inl b)))).all.congr
  exact fun W v => ⟨fun h _ hx => h ⟨_,W.tr.mem_trans hx (v a).prop⟩ hx,fun h _ => @h _⟩

end Ambient

end IU.CardinalFoundation.Survival
