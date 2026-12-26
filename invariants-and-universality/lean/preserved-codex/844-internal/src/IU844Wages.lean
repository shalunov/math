import IU844Room
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


def Paid (w r D R p J T g : M) : Prop :=
  ∀ a, a ∈ᵐ R → ∃ X Z, Losses J p a X ∧ Losses T g a Z ∧ Share w r D X Z

theorem FO.misses {α : Type} {j p a x : (α → M) → M}
    (hj : TermD j) (hp : TermD p) (ha : TermD a) (hx : TermD x) :
    PredD (fun v => Losses (j v) (p v) (a v) (x v)) := by
  unfold Losses
  inside

theorem FO.paid (w r D R p : M) : Internal₃ (Paid w r D R p) := by
  intro α j t g hj ht hg
  unfold Paid
  repeat' first | apply FO.misses | apply FO.share | in_step

theorem Losses.unique {P : M} (a₀ : Losses J p P X) (a₁ : Losses J p P Z) (zf : ZF M) :
    X = Z := zf.ext _ _ (fun x => (a₀ x).trans (a₁ x).symm)

theorem Losses.sub (a₀ : Losses J p a X) : Sub X J := fun x h => ((a₀ x).1 h).1

theorem Diff.partition (d : Diff T U V) (sub : Sub U T) : Disj U V ∧ Union U V T := by
  refine ⟨fun x xu xv => ((d x).1 xv).2 xu,fun x => ⟨?_,?_⟩⟩
  · exact fun p => (Classical.em (x ∈ᵐ U)).imp_right (fun h => (d x).2 ⟨p,h⟩)
  · exact fun p => p.elim (sub x) (fun h => ((d x).1 h).1)

theorem Union.app (un : Union U V T) (x y : M) : App T x y ↔ App U x y ∨ App V x y := by
  constructor
  · rintro ⟨p,pt,o⟩
    exact ((un p).1 pt).imp (fun h => ⟨p,h,o⟩) (fun h => ⟨p,h,o⟩)
  · rintro (⟨p,h,o⟩|⟨p,h,o⟩)
    · exact ⟨p,(un p).2 (.inl h),o⟩
    · exact ⟨p,(un p).2 (.inr h),o⟩

theorem Maps.merge {f h : M} (mf : Maps f U Y) (mg : Maps g V Y)
    (dis : Disj U V) (un : Union U V T) (join : Union f g h) : Maps h T Y := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a ah
    rcases (join a).1 ah with af|ag
    · obtain ⟨x,y,xu,o⟩ := mf.1.1 a af
      exact ⟨x,y,(un x).2 (.inl xu),o⟩
    · obtain ⟨x,y,xv,o⟩ := mg.1.1 a ag
      exact ⟨x,y,(un x).2 (.inr xv),o⟩
  · intro x xt
    rcases (un x).1 xt with xu|xv
    · obtain ⟨y,fy⟩ := mf.1.total xu
      exact ⟨y,(join.app x y).2 (.inl fy),fun z hz =>
        mf.1.unique (((join.app x z).1 hz).resolve_right (fun gz => dis x xu (mg.1.domain gz))) fy⟩
    · obtain ⟨y,gy⟩ := mg.1.total xv
      exact ⟨y,(join.app x y).2 (.inr gy),fun z hz =>
        mg.1.unique (((join.app x z).1 hz).resolve_left (fun fz => dis x (mf.1.domain fz) xv)) gy⟩
  · intro x y _ hy
    exact ((join.app x y).1 hy).elim (fun f => mf.2 _ _ (mf.1.domain f) f)
      (fun g => mg.2 _ _ (mg.1.domain g) g)

theorem Losses.join {f h : M} (p₀ : Losses U f a X) (p₁ : Losses V h a Z)
    (d : Disj U V) (un : Union U V T) (b₀ : ∀ x y, App f x y → App g x y)
    (b₁ : ∀ x y, App h x y → App g x y) (gf : Graph g T)
    (mf : Graph f U) (mh : Graph h V) (uz : Union X Z E) : Disj X Z ∧ Losses T g a E := by
  refine ⟨fun x x₁ x₂ => d _ (p₀.sub x x₁) (p₁.sub x x₂),?_⟩
  intro x
  rw [uz x,p₀ x,p₁ x,un x]
  constructor
  · rintro (⟨xu,y,fy,ya⟩|⟨xv,y,hy,ya⟩)
    · exact ⟨.inl xu,y,b₀ x y fy,ya⟩
    · exact ⟨.inr xv,y,b₁ x y hy,ya⟩
  · rintro ⟨xu|xv,y,gy,ya⟩
    · obtain ⟨z,fz⟩ := mf.total xu
      obtain rfl := gf.unique gy (b₀ x z fz)
      exact .inl ⟨xu,_,fz,ya⟩
    · obtain ⟨z,hz⟩ := mh.total xv
      obtain rfl := gf.unique gy (b₁ x z hz)
      exact .inr ⟨xv,_,hz,ya⟩

end IU844
