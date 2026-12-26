import IU841IntegralAdd
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}


open IU842 (mass)
variable {T A B : M}

structure Rises (h : d.Inputs K) (X T g : M) : Prop where
  fg : fn (el X) d.num g
  steps : fn d.N (fn (el X) d.num) T
  mono : ∀ i j f s, E i j → ap T i f → ap T j s →
    ∀ x a b, ap f x a → ap s x b → le a b
  sup : ∀ x a (b c : Money h.zf), ap g x a → matchCut d a b.val →
    (∀ i f y (r : Money h.zf), ap T i f → ap f x y → matchCut d y r.val → r ≤ c) → b ≤ c

def Short (f g n x : M) := ∃ a b i j k, IU842.G f x a ∧ IU842.G g x b ∧
  IU842.G a n i ∧ IU842.G b n j ∧ IU842.succ i k ∧ IU842.e k j

theorem shortIff (h : d.Inputs K) (ff : fn (el X) d.num f) (fg : fn (el X) d.num g)
    {a b : M} (xa : ap f x a) (xb : ap g x b) (n : NatI h.zf) :
    Short f g n.val x ↔
      (dig h.zf (apTyped ff.1 xa).2.1 n).next < dig h.zf (apTyped fg.1 xb).2.1 n := by
  have ia := (apTyped ff.1 xa).2.1
  have ib := (apTyped fg.1 xb).2.1
  constructor
  · rintro ⟨p,q,i,j,k,xp,xq,pi,qj,ik,kj⟩
    obtain rfl := apUnique ff xp xa
    obtain rfl := apUnique fg xq xb
    obtain rfl := apUnique ia pi (digitAt h.zf ia n)
    obtain rfl := apUnique ib qj (digitAt h.zf ib n)
    have ek := h.zf.unique ik (NN.step (dig h.zf ia n))
    rw [ek] at kj
    exact kj
  · exact fun e => ⟨_,_,_,_,_,xa,xb,digitAt h.zf ia n,digitAt h.zf ib n,
      NN.step (dig h.zf ia n),e⟩

theorem eventualClose (r : Rises h X T g) (n : NatI h.zf) (xx : E x X)
    (all : ∀ i f, ap T i f → Short f g n.val x) : False := by
  obtain ⟨a,⟨na,xa⟩,_⟩ := r.fg.2 _ xx
  obtain ⟨b,fb⟩ := realize h na
  have mb : matchCut d a b.val := (matchIff h).mpr ⟨na,b.ok,fb⟩
  let k := dig h.zf na.1 n
  have bound (i f y : M) (ti : ap T i f) (xy : ap f x y) :
      (dig h.zf (apTyped (apTyped r.steps.1 ti).2.1 xy).2.1 n).next < k :=
    (shortIff h (apTyped r.steps.1 ti).2 r.fg xy xa n).mp (all _ _ ti)
  obtain ⟨f,⟨ff,tf⟩,_⟩ := r.steps.2 d.z (zf842 h.zf).zero
  obtain ⟨y,⟨_,xy⟩,_⟩ := ff.2 _ xx
  obtain ⟨j,ej⟩ := NN.predecessor (lt_of_le_of_lt (NN.nonneg _) (bound _ _ _ tf xy))
  rw [NN.addOne] at ej
  have lo : grid h n k ≤ b := (fb n).1
  apply (not_lt_of_ge lo)
  apply lt_of_le_of_lt _ ((gridLt h n j k).mpr ((NN.nextGt _).trans_eq ej))
  apply r.sup _ _ _ _ xa mb
  intro t F p z tF xp mz
  obtain ⟨np,_,fp⟩ := (matchIff h).mp mz
  have hi : z < grid h n (dig h.zf np.1 n).next := (fp n).2
  apply hi.le.trans
  apply (gridLe h n _ _).mpr
  by_contra bad
  exact (not_lt_of_ge (ej.ge.trans (NN.nextLe (lt_of_not_ge bad)))) (bound _ _ _ tF xp)
end
end IU841.Link
