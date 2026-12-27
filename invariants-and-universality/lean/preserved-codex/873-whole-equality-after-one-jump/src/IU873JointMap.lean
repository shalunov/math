import IU873Simultaneous
/-! The actual joint as an internal map on the whole degree-vector
space. Finite joins in the model require no simultaneous choice of
representatives. -/
open IU16410 IU823FO IU881 IU873
noncomputable section
namespace IU873Whole
universe u
variable {M : Model.{u}} {I a H S₀ v : M.obj} {b : Real M}

/-- The first k entries of the internal enumeration together with b. -/
def PrefixJoint (l : Listing M S₀) (b : Real M) (v : M.obj) (k : N M) (j : Real M) :=
  ∀ t : Real M, TLe j t ↔ TLe b t ∧
    ∀ r : N M, r < k → ∀ x : Real M, degree x = read M v (l.index r).v → TLe x t

theorem prefix_definable (l : Listing M S₀) (b : Real M) (v : M.obj) :
    D (base M) (fun z => asN M z ≤ l.m → ∃ j, PrefixJoint l b v (asN M z) j) := by
  let k := Num.norm (V.root M)
  apply D.imp (k.le (Num.const l.m))
  apply D.exR
  let j := RV.view (V.last (base M))
  apply IU881.allR
  let t := RV.view (V.last (base M).up)
  apply D.iff (D.TLe j.up t)
  apply D.and (D.TLe (RV.const b) t)
  apply D.allN
  let r := Num.norm (V.last (base M).up.up)
  apply D.imp (r.lt k.up.up.up)
  apply IU881.allR
  let x := RV.view (V.last (base M).up.up.up)
  exact ((V.degree x).eq ((V.const v).rd (l.indexD r.up).v)).imp (D.TLe x t.up.up)

theorem joint_exists (l : Listing M S₀) (sub : M.sub S₀ I) (nat : M.sub S₀ M.omega)
    (hv : M.mem v (vectors M I)) (b : Real M) : ∃ j, IsJoint b S₀ v j := by
  have step (k : N M) : k ≤ l.m → ∃ j, PrefixJoint l b v k j := by
    apply D.ind (r:=fun k => k ≤ l.m → ∃ j, PrefixJoint l b v k j)
      (prefix_definable l b v) _ _ k
    · intro _
      exact ⟨b,fun _ => ⟨fun h => ⟨h,fun i hi => (lt0 i hi).elim⟩,And.left⟩⟩
    intro i ih h
    have im := Sle.mp h
    obtain ⟨j,t⟩ := ih (.inr im)
    obtain ⟨x,q⟩ := (mem_degrees _).mp
      (((mem_vectors _ _).mp hv).2 _ (sub _ (l.index_mem nat im)))
    refine ⟨join j x,fun y => ?_⟩
    rw [join_iff,t]
    constructor
    · rintro ⟨⟨baseLe,earlier⟩,last⟩
      refine ⟨baseLe,fun r hr z e => ?_⟩
      rcases ltS.mp hr with rfl|u
      · exact ((degree_eq _ _).mp (e.trans q)).1.trans last
      exact earlier r u z e
    rintro ⟨baseLe,rows⟩
    exact ⟨⟨baseLe,fun r hr => rows r (ltS.mpr (.inr hr))⟩,rows i (next i) x q.symm⟩
  obtain ⟨j,q⟩ := step l.m (refl _)
  refine ⟨j,fun t => (q t).trans ?_⟩
  apply and_congr_right
  intro _
  constructor
  · intro rows i hi
    obtain ⟨r,hr,rfl⟩ := l.index_onto i hi
    exact rows r hr
  exact fun rows r hr => rows _ (l.index_mem nat hr)

/-- Unique degree, with no choice of an element of the degree. -/
def jointValue (S₀ : M.obj) (b : Real M) (v : M.obj) :=
  pick (degree b) fun d => ∃ j, IsJoint b S₀ v j ∧ d = degree j

def jointMap (I S₀ : M.obj) (b : Real M) :=
  graphOn M (vectors M I) (jointValue S₀ b)

theorem jointValue_definable (S₀ : M.obj) (b : Real M) : V (base M) (jointValue S₀ b) := by
  apply V.pick (r:=fun v d => ∃ j, IsJoint b S₀ v j ∧ d = degree j) (V.const _)
  apply D.exR
  let j := RV.view (V.last (base M).up)
  exact (isJointD b S₀ (V.root M).up.up j).and ((V.last (base M)).up.eq (V.degree j))

theorem jointValue_eq {j : Real M} (h : IsJoint b S₀ v j) :
    jointValue S₀ b v = degree j := by
  apply pick_spec (p:=fun d => ∃ k, IsJoint b S₀ v k ∧ d = degree k) ⟨j,h,rfl⟩
  rintro _ ⟨k,e,rfl⟩
  exact joint_same e h

theorem read_joint (hv : M.mem v (vectors M I)) {j : Real M} (h : IsJoint b S₀ v j) :
    read M (jointMap I S₀ b) v = degree j :=
  (rd_graph (jointValue_definable _ _) hv).trans (jointValue_eq h)

theorem joint_law (d : lists M I a) (l : Listing M (essentials I a H))
    (matchBase : Matched (essentials I a H) a b) :
    ImageLaw I a (jointMap I (essentials I a H) b) b := by
  have nat := essentials_nat d H
  apply (image_iff _ _ _ _).mpr
  constructor
  · apply maps_graph (jointValue_definable _ _)
    intro v hv
    obtain ⟨j,hj⟩ := joint_exists l (essentials_sub I a H) nat hv b
    rw [jointValue_eq hj]
    exact in_degrees _
  intro B _
  have eq (z : Real M) :
      output I a (jointMap I (essentials I a H) b) z = degree (l.joint a b z) :=
    read_joint (vector_in I a z) (actual_joint d l b z)
  simp only [eq]
  exact l.joint_law nat matchBase (fun x => M.mem x B)

end IU873Whole
