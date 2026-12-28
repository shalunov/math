import PetalRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {N D X V r : ZFSet.{u}} (U : TransitiveZFC N) (inc : M ⊆ N)
    {Q : InternalForcing M} (w : IsCohen M X omega Q)

include B U inc w in
theorem separate_petals (xm : X ∈ M)
    (dm : D ∈ N) (sub : D ⊆ Q.carrier) (big : ¬ Below N D omega) :
    ∃ A ∈ N, A ⊆ D ∧ ¬ Below N A omega ∧ ∃ r ∈ M, (∀ p ∈ A, r ⊆ p) ∧
      ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ SharedOutside X r p q := by
  obtain ⟨V,r,h⟩ := finite_root B U inc w dm sub big
  obtain ⟨vm,s,l,rm,f,col⟩ := h
  have m := petal_graph_in B U inc vm xm rm
  obtain ⟨A,am,d,k⟩ := model_separated U vm m
    (fun _ i => rel_mem.mpr ⟨i,i,.inl rfl⟩) (by
      intro p i q j e
      refine rel_mem.mpr ⟨j,i,?_⟩
      rcases (rel_mem.mp e).2.2 with e|⟨x,c,a,o,b,t,z,v,y,w⟩
      · exact .inl e.symm
      exact .inr ⟨x,c,b,t,a,o,y,w,z,v⟩)
  have g : ¬ Below N A omega := by
    intro b
    apply l
    apply small_columns B U inc vm am m b
    · intro p i
      obtain ⟨q,j,e⟩ := k p i
      refine ⟨_,j,rel_mem.mpr ⟨d.1 j,i,?_⟩⟩
      rcases (rel_mem.mp e).2.2 with e|⟨x,c,a,o,b,t,z,v,y,w⟩
      · exact .inl e.symm
      exact .inr ⟨x,c,b,t,a,o,y,w,z,v⟩
    exact fun _ i => petal_row_small B U inc w ⟨vm,s,l,rm,f,col⟩ sub xm (d.1 i)
  obtain ⟨p,i⟩ := large_nonempty B U inc vm l
  have pc := sub (s i)
  have pm := Q.down Q.carrier_mem pc
  have x : r ∈ M := finite_from_ground B (fun _ j => B.transitive pm (f p i j))
    ((w.finite ⟨p,pc⟩).subset fun _ j => f _ i j)
  exact ⟨_,am,fun _ i => s (d.1 i),g,r,x,fun _ i => f _ (d.1 i),
    fun _ i _ j ne e => ne (d.2 _ i _ j (rel_mem.mpr ⟨d.1 i,d.1 j,.inr e⟩))⟩

def OnSupport (p x : ZFSet.{u}) := ∃ b ∈ digits, pair x b ∈ p

/-- Both the thinned family and its size assertion are internal. The
finite common partial function and its domain lie in the original ground. -/
def AddDelta (N X : ZFSet.{u}) (Q : InternalForcing M) :=
  ∀ D ∈ N, D ⊆ Q.carrier → ¬ Below N D omega →
    ∃ A ∈ N, A ⊆ D ∧ ¬ Below N A omega ∧
    ∃ r ∈ M, ∃ d ∈ M, d ⊆ X ∧ Small M omega d ∧ IsFunc d digits r ∧
      (∀ p ∈ A, r ⊆ p) ∧
      ∀ p q : Q.Conditions, p.val ∈ A → q.val ∈ A → p ≠ q →
        (∀ x, OnSupport p.val x ∧ OnSupport q.val x ↔ x ∈ d) ∧
        (∀ x a b, pair x a ∈ p.val → pair x b ∈ q.val → a = b) ∧
        ∃ t : Q.Conditions, Q.le t p ∧ Q.le t q

include B U inc w in
theorem add_delta (xm : X ∈ M) : AddDelta N X Q := by
  intro D dm sub l
  obtain ⟨A,am,k,b,r,rm,f,s⟩ := separate_petals B U inc w xm dm sub l
  obtain ⟨p,j⟩ := large_nonempty B U inc am b
  obtain ⟨_,i,im,u,z,o⟩ := (w.cond p).mp (sub (k j))
  let d := ZFSet.sep (OnSupport r) X
  have bits := B.bits
  have pr := two bits rm
  have m : d ∈ M := coded B.space xm pr (by unfold OnSupport; uniform_def B.space pr)
  have t : d ⊆ i := by
    intro x h
    obtain ⟨_,_,_,e⟩ := mem_sep.mp h
    exact (pair_mem_prod.mp (o.1 (f _ j e))).1
  have g : IsFunc d digits r := by
    refine ⟨?_,?_⟩
    · intro y a
      obtain ⟨x,v,y,c,rfl⟩ := mem_prod.mp (o.1 (f _ j a))
      exact pair_mem_prod.mpr ⟨mem_sep.mpr ⟨u v,y,c,a⟩,c⟩
    intro x h
    obtain ⟨_,y,_,e⟩ := mem_sep.mp h
    exact ⟨_,e,fun _ a => func_single o (f _ j a) (f _ j e)⟩
  refine ⟨A,am,k,b,r,rm,d,m,fun _ h => (mem_sep.mp h).1,
    B.finite_small m ((finite_domain z).subset (fun _ h => t h)),g,f,?_⟩
  intro p q a h ne
  obtain ⟨_,px,pf⟩ := w.typed p
  obtain ⟨_,_,qf⟩ := w.typed q
  have both {x y z} (i : pair x y ∈ p.val) (j : pair x z ∈ q.val) :
      OnSupport r x := by
    obtain ⟨c,d⟩ := pair_mem_prod.mp (pf.1 i)
    have e := (pair_mem_prod.mp (qf.1 j)).2
    by_contra m
    exact s _ a _ h (fun k => ne (Subtype.ext k)) ⟨x,px c,y,d,z,e,i,
      fun u => m ⟨y,d,u⟩,j,fun u => m ⟨z,e,u⟩⟩
  have agree (x y z) (i : pair x y ∈ p.val) (j : pair x z ∈ q.val) : y = z := by
    obtain ⟨_,_,v⟩ := both i j
    exact (func_single pf i (f _ a v)).trans (func_single qf (f _ h v) j)
  refine ⟨?_,agree,w.merge B p q ?_⟩
  · intro x
    constructor
    · rintro ⟨⟨_,_,e⟩,_,_,g⟩
      exact mem_sep.mpr ⟨px (pair_mem_prod.mp (pf.1 e)).1,both e g⟩
    intro i
    obtain ⟨_,y,r,t⟩ := mem_sep.mp i
    exact ⟨⟨_,r,f _ a t⟩,_,r,f _ h t⟩
  rintro ⟨x,y,z,_,_,i,j,e⟩
  exact e (agree x y z i j)

end IU1634.Internal
