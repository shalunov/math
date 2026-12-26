import IU642MarkerCross

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

variable {F : Real M → Real M}

theorem dsplice {x y : Γ → Real M} (a : RV A x) (b : RV A y) (c : Num A i) :
    RV A (fun z => splice (x z) (y z) (i z)) := by
  have n := Num.norm (V.last A)
  apply FnV.tape
  exact Num.cond (n.lt c.up) (a.up.bit.call n) (b.up.bit.call n)

theorem splice_same {x y u v : Real M} {n b : N M} (e : Agree x y b) (g : Agree u v n) :
    Agree (splice x u b) (splice y v b) n := by
  intro i h
  rw [splice_bit,splice_bit]
  split
  next p => exact e _ p
  next => exact g _ h

theorem agreeRefl (x : Real M) (n : N M) : Agree x x n := fun _ _ => rfl

theorem splice_eq {x y : Real M} {b : N M} (e : Agree x y b) (z : Real M) :
    splice x z b = splice y z b :=
  Real.by_bit fun i => splice_same e (agreeRefl z (S i)) i (next _)

theorem bandLater (x y : Real M) {l k r : N M} (u : l ≤ k) (v : k ≤ r) :
    band x y k r ≤ band x y l r := by
  apply inRange v (P:=fun i => band x y k i ≤ band x y l i)
  · mdef
  · rw [bandInit]; exact zle _
  intro i h _ ih
  rw [bandSucc,bandSucc,ite_eq_right (nlt h),ite_eq_right (nlt (ll u h))]
  exact monoL _ (mulMono ih _)

theorem Tail.later {x y : Real M} {l q n : N M} (h : Tail x y q l) (e : l ≤ n) :
    Tail x y q n := fun _ k => ll (mulMono (bandLater _ _ e k) _) (h _ (ll e k))

theorem dtail {x y : Γ → Real M} (a : RV A x) (b : RV A y) (c : Num A i) (d : Num A j) :
    D A (fun z => Tail (x z) (y z) (i z) (j z)) := by
  unfold Tail
  apply D.allN
  have n := Num.norm (V.last A)
  exact (d.up.le n).imp ((dprod (dband a.up b.up d.up n) c.up).le (dfac n))

/-- A finite family of closed tests can be uniformly bounded in the model,
even when its prefix length is not a standard integer. -/
theorem finiteUniform {P : N M → Real M → Prop} (p : Local P)
    (up : ∀ {n k}, n ≤ k → ∀ x, P n x → P k x)
    (b : N M) (dep : ∀ n x y, Agree x y b → P n x → P n y)
    (h : ∀ x, ∃ n, P n x) : ∃ n, ∀ x, P n x := by
  by_contra no
  have d : Local (fun n x => ¬ P n x) := fun i a => (p i a).neg
  have ne (n) : ∃ x, ¬ P n x := by
    by_contra u
    exact no ⟨n,fun x => Classical.byContradiction fun k => u ⟨x,k⟩⟩
  obtain ⟨x,v⟩ := cluster d (fun u _ w q => w (up u _ q)) ne
  obtain ⟨n,t⟩ := h x
  obtain ⟨y,g,j⟩ := v n b
  exact j (dep _ x y g t)

theorem uniform_map (df : MapCode F) (cf : Continuous F) (n : N M) :
    ∃ l, ∀ x y, Agree x y l → Agree (F x) (F y) n := by
  let P := fun (l : N M) (x : Real M) => ∃ y, Agree x y l ∧ ¬ Agree (F x) (F y) n
  have d : Local P := by
    intro Γ A i x a u
    unfold P
    apply D.exR
    have v := RV.view (V.last A)
    exact (dagree u.up v a.up).and (dagree (df u.up) (df v) (Num.const _)).neg
  by_contra no
  have ne (l) : ∃ x, P l x := by
    by_contra e
    exact no ⟨l,fun x y h => Classical.byContradiction fun t => e ⟨x,y,h,t⟩⟩
  have down {i j} (g : i ≤ j) (x) (h : P j x) : P i x := by
    obtain ⟨y,e,t⟩ := h
    exact ⟨y,e.short g,t⟩
  obtain ⟨x,v⟩ := cluster d down ne
  obtain ⟨l,t⟩ := cf x n
  obtain ⟨a,h,b,e,g⟩ := v l l
  exact g ((t a h).flip.chain (t b (h.chain e)))

def Flat (F : Real M → Real M) (b q l : N M) (z : Real M) :=
  ∀ x y, Tail (F (splice x z b)) (F (splice y z b)) q l

theorem flat_local (df : MapCode F) (b q : N M) : Local (Flat F b q) := by
  intro Γ A i z a h
  unfold Flat
  apply allReals; apply allReals
  have x := RV.view (V.last A).up
  have y := RV.view (V.last A.up)
  exact dtail (df (dsplice x h.up.up (Num.const _))) (df (dsplice y h.up.up (Num.const _)))
    (Num.const _) a.up.up

theorem flat_closed (cf : Continuous F) (b q l : N M) :
    MSClosed (Flat F b q l) := by
  intro z g x y r lr
  obtain ⟨s,u⟩ := cf (splice x z b) r
  obtain ⟨t,v⟩ := cf (splice y z b) r
  obtain ⟨a,h,c⟩ := g (s+t)
  rw [band_same (u _ (splice_same (agreeRefl x b) (h.short (leP _ _))))
    (v _ (splice_same (agreeRefl y b) (h.short (leQ _ _))))]
  exact c _ _ _ lr

theorem flat_cover (df : MapCode F) (hf : ∀ x y, Harm x y → Harm (F x) (F y))
    (b q : N M) (z : Real M) : ∃ l, Flat F b q l z := by
  let P := fun l a => Tail (F (splice (left a) z b)) (F (splice (right a) z b)) q l
  have d : Local P := fun u a => dtail (df (dsplice (dleft a) (RV.const _) (Num.const _)))
    (df (dsplice (dright a) (RV.const _) (Num.const _))) (Num.const _) u
  have dep (n x y) (e : Agree x y (ev b)) : P n x → P n y := by
    unfold P; rw [splice_eq e.left,splice_eq e.right]; exact id
  have good (a) : ∃ n, P n a := by
    apply tail_small (hf _ _ (same_far (b:=b) _))
    intro j h
    rw [splice_end _ _ _ j h,splice_end _ _ _ j h]
  obtain ⟨n,w⟩ := finiteUniform d (fun u _ h => Tail.later h u) _ dep good
  refine ⟨n,fun x y => ?_⟩
  have p := w (join x y)
  unfold P at p
  rwa [left_join,right_join] at p

theorem stabilize (df : MapCode F) (cf : Continuous F)
    (hf : ∀ x y, Harm x y → Harm (F x) (F y)) (b q : N M) :
    ∃ v l, ∀ z, Fits z v → Flat F b q l z := by
  have d : DefSet (M:=M) (fun _ => True) := by
    intro Γ A x _; exact (D.no A).neg.congr (by simp)
  obtain ⟨v,l,_,_,h⟩ := cylinder_cover d (flat_local df b q) (fun _ _ => trivial)
    (flat_closed cf b q) (fun z _ => flat_cover df hf b q z) 0 ⟨_,paddedFits _,trivial⟩
  exact ⟨v,l,fun z g => h z g trivial⟩
end IU823FO.CM642
