import IU1643DBounds

namespace InvariantsUniversality.FixedMoving.Decoder
open Cardinal Order InvariantsUniversality.MissingColors Iteration FOL
noncomputable section
open scoped Classical Cardinal

variable {D : Book} {X Y Z : Type}

def transform (f : Fn D X Y) (b : X → Y → Z) : Fn D X Z := by
  let v (x : X) (p : P) (z : Z) := ∃ y, f.val x p y ∧ b x y = z
  refine ⟨v,⟨?_,?_,?_⟩⟩
  · intro p x
    obtain ⟨q,y,e,h⟩ := f.property.1 p x
    exact ⟨q,_,e,y,h,rfl⟩
  · rintro x p y z ⟨j,a,rfl⟩ ⟨k,c,rfl⟩
    exact congrArg (b x) (f.property.2.1 _ _ _ _ a c)
  · rintro x p q y ⟨j,a,rfl⟩ e
    exact ⟨j,f.property.2.2 _ _ _ _ a e,rfl⟩

def a₀ : A := Classical.choice (mk_ne_zero_iff.mp (by rw [label_card]; exact (aleph_pos _).ne'))
def k₀ : K := Classical.choice (mk_ne_zero_iff.mp (by rw [label_card]; exact (aleph_pos _).ne'))

def Candidate (D : Book) (hs : κ₀.IsStrongLimit) (uv : K × K) (p : P) (y : K) :=
  ∃ (f : Guest D) (n : ℕ) (x : A) (m t : ℕ),
    tag hs f (n,a₀) m = uv.1 ∧ tag hs f (0,x) t = uv.2 ∧
    (level y ≤ m ∨ level y ≤ t) ∧ f.val (n,x) p y

abbrev Host (D : Book) := Fn D (K × K) K

def Matches (d : Host D) (f : Guest D) (a : Fn D ℕ K) (b : Fn D A K) : Prop :=
  ∀ n x p u v y z, a.val n p u → b.val x p v → f.val (n,x) p y →
    d.val (u,v) p z → z = y

/-- One square host name works simultaneously for every total table name.
The guest determines two entire map names. Each equation is preserved
at every common refinement deciding the four relevant values. -/
theorem compile_names (hs : κ₀.IsStrongLimit) (onto : Function.Surjective D) :
    ∃ d : Host D, ∀ f : Guest D, ∃ a b, Matches d f a b := by
  refine ⟨resolve D (Candidate D hs) k₀,fun f => ?_⟩
  obtain ⟨i,c,stable⟩ := two_bounds onto f
  refine ⟨transform (genericName D i) (fun n m => tag hs f (n,a₀) m),
    transform c (fun x t => tag hs f (0,x) t),?_⟩
  rintro n x p u v y z ⟨m,hm,rfl⟩ ⟨t,ht,rfl⟩ fy hz
  have bounds := stable x p t ht p (refl ..) n m y hm fy
  rcases resolved hz with ⟨q,e,hq⟩|no
  · obtain ⟨w,n',x',m',t',l,r,h,zq⟩ := hq
    obtain ⟨left,readL⟩ := shared l
    obtain ⟨right,readR⟩ := shared r
    have eqn : n' = n := congrArg Prod.fst left
    have eqx : x' = x := congrArg Prod.snd right
    subst n' x'
    have fz : f.val (n,x) q z := h.elim (fun a => readL _ _ _ a zq)
      (fun b => readR _ _ _ b zq)
    exact f.property.2.1 _ _ _ _ (f.property.2.2 _ _ _ _ fz e) fy
  · exact False.elim (no p (refl ..) y ⟨p,refl ..,f,n,x,m,t,rfl,rfl,bounds,fy⟩)

end
end InvariantsUniversality.FixedMoving.Decoder
