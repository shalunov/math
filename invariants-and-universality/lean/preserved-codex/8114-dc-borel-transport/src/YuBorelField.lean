import YuRegular

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {P₀ : Real M → Real M → Prop} {n : N M}
def Joint (P : Real M → Real M → Prop) := InnerPair (fun _ => P)

theorem joint_code (h : Coded (sq M) (fun p => P₀ p.1 p.2)) : Joint P₀ := by
  obtain ⟨r,_,e⟩ := h
  intro Γ A i x y _ a b
  exact (IU8111DC.evalD (sq M) (RV.const r) (a.v.ord b.v)).congr
    fun z => (e (x z,y z)).symm

theorem encode_local (dc : DC M) (d : Joint P₀)
    (l : ∀ y, Local n (fun x => P₀ x y)) (r : ∀ x, Local n (P₀ x)) :
    ∃ f, RealMap f ∧ ∀ x y, OpenAt (f x) 0 y ↔ P₀ x y := by
  let p := fun x w => n ≤ lo w ∧ P₀ x (sample w)
  have t : RuleIn p := fun u v => ((Num.const _).le v.lo).and (d (Num.const 0) u (sampleD v))
  have b (i) : Coded (cant M) (fun x => p x i) :=
    whole (P:=fun x => p x i) ((fixed dc _ _).both ((input dc).local_test dc
      (fun u => d (Num.const 0) u (RV.const _)) (l _)))
  obtain ⟨f,h,e⟩ := open_map t b
  refine ⟨f,h,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨w,m,v⟩
    obtain ⟨a,u⟩ := (e x w).mp m
    exact r x _ _ (((sample_mem w).same v).mono a) u
  intro u
  exact ⟨Cyl y n,(e x _).mpr ⟨by rw [length_cyl]; exact refl _,
    r x _ _ (agreeCyl (sample_mem _)) u⟩,own y n⟩

theorem leaf_regular (dc : DC M) (k : N M) :
    Regular (fun x y : Real M => CylTest (sq M) (M.ordered x.v y.v) k) := by
  let R := fun x y : Real M => CylTest (sq M) (M.ordered x.v y.v) k
  let n := lo (pred k)
  have h : Joint R := fun _ a b => cylTestD (sq M) (a.v.ord b.v) (Num.const _)
  have tr (x y s t : Real M) (a : Agree x s n) (b : Agree y t n) (c : R x y) : R s t :=
    ⟨c.1,(((sq M).near (x,y) (s,t) n).mp ⟨a,b⟩).symm.trans c.2⟩
  have l (y) : Local n (fun x => R x y) := fun _ _ a => tr _ _ _ _ a (fun _ _ => rfl)
  have r (x) : Local n (R x) := fun _ _ b => tr _ _ _ _ (fun _ _ => rfl) b
  obtain ⟨f,a,p⟩ := encode_local dc h l r
  obtain ⟨g,b,q⟩ := encode_local dc (P₀:=fun x y => ¬R x y)
    (fun i u v => (h i u v).neg) (fun y => (l y).neg) (fun x => (r x).neg)
  refine fun m => ⟨f,g,a,b,fun x => ⟨fun j => ?_,fun y => ⟨(p x y).mpr,(q x y).mpr⟩⟩⟩
  have z : size (Both (f x) (g x) j) j = 0 :=
    (Card.zero (P:=slice (Both (f x) (g x) j) j) fun _ ⟨y,_,v,w⟩ =>
      (q x y).mp (stage_open _ w) ((p x y).mp (stage_open _ v))).value
  rw [z,zero_stretch]; exact zle _

theorem borel_regular (dc : DC M) (b : Coded (sq M) (fun p => P₀ p.1 p.2)) :
    Regular P₀ := by
  obtain ⟨r,h,e⟩ := b
  let R := fun i (x y : Real M) => low (sq M) r (M.ordered x.v y.v) i
  have d : InnerPair R := fun i u v => lowD (sq M) (RV.const r) (u.v.ord v.v) i
  suffices s : ∀ i, Regular (R i) from
    (s (nilW M)).rewrite fun x y => e (x,y)
  apply h.induct (P:=fun i => Regular (R i)) (regularD dc d (Num.norm (V.root M)))
  intro t ih
  let l := tag r t
  have val (x y : Real M) : R t x y ↔
      gate (sq M) (M.ordered x.v y.v) l t (fun i => R i x y) (fun i => R i x y) :=
    recurse (sq M) r _ h t
  by_cases u : lo l = 0
  · apply (regular_union dc (R:=fun i => R (child t i))
      (fun i => d (childD (Num.const _) i)) (fun i => ih i (.inl u))).rewrite
    intro x y
    rw [val]
    simp only [gate,Ne.symm (nz (M:=M)),u,ne_eq,not_true_eq_false,false_and,or_false,true_and]
  by_cases v : lo l = 1
  · apply (ih 0 (.inr ⟨v,rfl⟩)).negate.rewrite
    intro x y
    rw [val]
    simp only [gate,nz,v,ne_eq,not_true_eq_false,false_and,or_false,true_and,false_or,and_false]
  apply (leaf_regular dc (hi l)).rewrite
  intro x y
  rw [val]
  simp only [gate,u,v,ne_eq,not_false_eq_true,true_and,false_and,false_or]

end IU8114.Transport
