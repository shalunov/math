import FiniteCover1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {W U₀ a b d t v w s f : S.{u}}
  {F : Type} [Fintype F] [Zero F]

def Vector (V W : S.{u}) (N : Clock O) (F : Type) [Fintype F] [Zero F] (v : S.{u}) :=
  Sparse V O W (N.tick (Fintype.card F)) (token N (0 : F)) v

def Value (N : Clock O) (v x : S.{u}) (i : F) :=
  (i = 0 ∧ ∀ y ∈ N.tick (Fintype.card F), pairSet x y ∉ v) ∨
  (i ≠ 0 ∧ pairSet x (token N i) ∈ v)

theorem valueIff {i : F} (fn : SetFunction s (N.tick (Fintype.card F)) v)
    (nz : ∀ x ∈ s, pairSet x (token N (0 : F)) ∉ v) :
    Value N v a i ↔ (i = 0 ∧ a ∉ s) ∨ pairSet a (token N i) ∈ v := by
  constructor
  · rintro (⟨e,h⟩|⟨_,h⟩)
    · refine .inl ⟨e,fun hx => ?_⟩
      obtain ⟨_,hy,u⟩ := (fn.2 _ hx).1
      exact h _ hy u
    exact .inr h
  rintro (⟨e,h⟩|h)
  · exact .inl ⟨e,fun _ _ p => h (typed fn p).1⟩
  exact .inr ⟨fun e => nz _ (typed fn h).1 (e ▸ h),h⟩

theorem Vector.atKey (p : Vector V W N F v) (down : ∀ n ∈ O, Normalize.sub n O) (a : S.{u}) :
    ∃! i : F, Value N v a i := by
  obtain ⟨s,_,_,_,fn,h⟩ := p
  by_cases ha : a ∈ s
  · obtain ⟨y,hy,e⟩ := (fn.2 a ha).1
    obtain ⟨i,eq⟩ := tokenOnto down hy
    have u := (PSet.Mem.congr_left (pairSet_congr (.refl a) eq)).mp e
    refine ⟨i,(valueIff fn h).mpr (.inr u),fun j hj => ?_⟩
    exact tokenInj (unique fn (((valueIff fn h).mp hj).resolve_left (fun l => l.2 ha)) u)
  refine ⟨0,(valueIff fn h).mpr (.inl ⟨rfl,ha⟩),fun j hj => ?_⟩
  exact (((valueIff fn h).mp hj).resolve_right (fun u => ha (typed fn u).1)).1

theorem Vector.sub (p : Vector V W N F v) (down : ∀ n ∈ O, Normalize.sub n O)
    (r : Vector V W N F w)
    (agree : ∀ x ∈ W, ∀ i : F, Value N v x i → Value N w x i) : Normalize.sub v w := by
  obtain ⟨_,_,h,_,fn,nz⟩ := p
  obtain ⟨_,_,_,_,g,b⟩ := r
  intro z hz
  obtain ⟨x,hx,y,hy,u⟩ := fn.1 _ hz
  obtain ⟨i,l⟩ := tokenOnto down hy
  have e := u.trans (pairSet_congr (.refl _) l)
  have t := (PSet.Mem.congr_left e).mp hz
  have q := (valueIff g b).mp (agree _ (h _ hx) i ((valueIff fn nz).mpr (.inr t)))
  exact (PSet.Mem.congr_left e).mpr (q.resolve_left (fun m => nz _ hx (m.1 ▸ t)))

theorem valueD (ho : O ∈ V) (p : Ordinary.T c R x) (q : Ordinary.T c R y) (i : F) :
    D c R (fun r => Value N (x r) (y r) i) := by
  by_cases e : i = 0
  · exact ((con c (c.down ho (N.mem (Fintype.card F)))).all
      (p.wk.edge q.wk (var c)).neg).iff (fun _ => by simp [Value,e])
  exact (p.edge q (con c (c.down ho (N.mem (Fintype.equivFin F i).val)))).iff (fun _ => by simp [Value,e,token])

end IU1795.Ordinary.Transport
end
