import IUBankStationary

/-! Simultaneous diagonal club closure at the internal second uncountable
cardinal, without external well-foundedness or standard natural numbers. -/
namespace IU13B1.Reflection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {M : ZFCModel.{u}} {a i x y b S f F : M.obj}

def Stationary (M : ZFCModel.{u}) (S : M.obj) : Prop :=
  M.sub S M.omegaTwo ∧ ∀ C, Club M C → ∃ a, M.mem a S ∧ M.mem a C

theorem whole (M : ZFCModel.{u}) : Club M M.omegaTwo :=
  ⟨fun _ h => h, fun _ h => larger (two_inf M) h, fun _ h _ => h⟩

theorem reach (hx : M.mem x M.omegaTwo) (hi : M.mem i M.omegaTwo) :
    ∃ z, M.mem z M.omegaTwo ∧ M.mem x z ∧ M.mem i z := by
  have o := M.laws.omegaTwo_spec.1.1
  obtain ⟨a,h,k⟩ := larger (two_inf M) hx
  rcases o.2.2 _ _ hx hi with e|e|e
  · exact ⟨a,h,k,e ▸ k⟩
  · obtain ⟨c,hc,d⟩ := larger (two_inf M) hi
    exact ⟨c,hc,o.2.1 _ hc _ d _ e,d⟩
  · exact ⟨a,h,k,o.2.1 _ h _ k _ e⟩

theorem diagonal_bounds (m : M.Map F M.omegaTwo (M.power M.omegaTwo))
    (clubs : ∀ j, M.mem j M.omegaTwo → Club M (M.app F j)) :
    ∃ B, M.Map B M.omegaTwo M.omegaTwo ∧
      ∀ z, M.mem z M.omegaTwo → M.mem z (M.app B z) ∧
        ∀ j C, M.mem j z → M.atPair F j C →
          ∃ y, M.mem y C ∧ M.mem z y ∧ M.mem y (M.app B z) := by
  obtain ⟨R,h⟩ := M.relate M.omegaTwo M.omegaTwo (M.env F)
    (fun s => M.mem (s 0) (s 1) ∧ ∀ j C, M.mem j (s 0) → M.atPair (s 2) j C →
      ∃ y, M.mem y C ∧ M.mem (s 0) y ∧ M.mem y (s 1)) (by int16410)
  apply select h
  intro z hz
  have o := M.laws.omegaTwo_spec.1.1
  obtain ⟨D,d⟩ := M.relate z M.omegaTwo (push F (M.env z))
    (fun s => ∃ C, M.atPair (s 2) (s 0) C ∧ M.mem (s 1) C ∧ M.mem (s 3) (s 1))
    (by int16410)
  change M.Rel z M.omegaTwo D (fun j y => ∃ C, M.atPair F j C ∧
    M.mem y C ∧ M.mem z y) at d
  obtain ⟨g,hg,r⟩ := select d (fun j hj => by
    have j₂ := o.1 _ hz _ hj
    obtain ⟨v,hv,t⟩ := (clubs j j₂).unb _ hz
    exact ⟨v,(clubs j j₂).sub _ hv,_,(m.2 _ j₂).2,hv,t⟩)
  obtain ⟨b,hb,t⟩ := bounded_map (ordinal_small hz) hg
  obtain ⟨c,hc,zc,bc⟩ := reach hz hb
  refine ⟨c,hc,zc,?_⟩
  intro j C hj p
  obtain ⟨C',p',u,v⟩ := r j hj
  have e : C' = C := (map_at m p').symm.trans (map_at m p)
  exact ⟨_,e ▸ u,v,o.2.1 _ hc _ bc _ (t _ hj)⟩

theorem diagonal (m : M.Map F M.omegaTwo (M.power M.omegaTwo))
    (clubs : ∀ j, M.mem j M.omegaTwo → Club M (M.app F j)) :
    ∃ X, Club M X ∧ ∀ a, M.mem a X → ∀ i, M.mem i a → M.mem a (M.app F i) := by
  obtain ⟨B,b,t⟩ := diagonal_bounds m clubs
  obtain ⟨X,c,sub,k⟩ := joint_club (whole M) b
  refine ⟨X,c,?_⟩
  intro a ha i hi
  have a₂ := sub _ ha
  have o := M.laws.omegaTwo_spec.1.1
  have oa := ord_mem o a₂
  have i₂ := o.1 _ a₂ _ hi
  apply (clubs i i₂).closed _ a₂
  refine ⟨⟨i,hi⟩,?_⟩
  intro x hx
  have step (w) (hw : M.mem w a) :
      ∃ z, M.mem z a ∧ M.mem w z :=
    ⟨_,k _ ha _ _ hw (b.2 _ (o.1 _ a₂ _ hw)).2,(t _ (o.1 _ a₂ _ hw)).1⟩
  have both : ∃ z, M.mem z a ∧ M.mem i z ∧ M.mem x z := by
    rcases oa.2.2 _ _ hi hx with e|e|e
    · obtain ⟨z,h,p⟩ := step _ hi
      exact ⟨z,h,p,e ▸ p⟩
    · obtain ⟨z,h,p⟩ := step _ hx
      exact ⟨z,h,oa.2.1 _ h _ p _ e,p⟩
    · obtain ⟨z,h,p⟩ := step _ hi
      exact ⟨z,h,p,oa.2.1 _ h _ p _ e⟩
  obtain ⟨z,hz,iz,xz⟩ := both
  have z₂ := o.1 _ a₂ _ hz
  obtain ⟨y,hy,zy,yb⟩ := (t z z₂).2 i _ iz (m.2 _ i₂).2
  have ya := oa.1 _ (k _ ha _ _ hz (b.2 _ z₂).2) _ yb
  exact ⟨y,hy,ya,oa.2.1 _ ya _ zy _ xz⟩

end IU13B1.Reflection
