import CrossUniform
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

/-- The input sequence is now an arbitrary internal array of actual forcing
names. At a closed cut the output lives in the genuine prefix extension.
The full iteration and its chain bound are still hypotheses. -/
theorem bank_of_names {τ Y : M.obj} (it : Iteration M P L T D)
    (hc : Bank13B2.chain M P L) (m : M.Map τ M.omegaTwo Y) :
    let B := graph it.orderOn
    ∃ b, M.Map b M.omegaTwo M.omegaTwo ∧
      ∀ C₀, Bank13B2.Club M C₀ → ∃ a Q, M.mem a C₀ ∧ M.Cofinality M.omegaOne a ∧
        closedUnder M b a ∧ ∃ c : Cut M P a Q,
        ∀ {G : Set M.obj} (g : Generic (internalOrder it.orderOn) G),
        ∃ h : Generic (internalOrder (cut_order it.orderOn c)) (segment M G Q),
          let W := graph (cut_order it.orderOn c)
          let E := extension W h
          let e := checkInclusion W h
          ∃ Z, output E (e.j a) (e.j M.omegaOne) E.omega Z ∧
            ∀ x, M.mem x a → ∀ i, M.mem i M.omegaOne → ∀ n, M.mem n M.omega →
              (E.mem (e.j n) (E.app (E.app Z (e.j x)) (e.j i)) ↔
                (extension B g).mem (check B g (M.ordered i n)) (g.name (M.app τ x))) := by
  intro B
  obtain ⟨I,hi⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨N,A,t,k⟩ := digit_family B I m
  obtain ⟨_,_,_,b,_,_,hb,_,f⟩ := internal_transfinite_real_bank it hc t
  refine ⟨b,hb,?_⟩
  intro C₀ club
  obtain ⟨a,Q,_,ha,cf,cl,c,_,_,_,r⟩ := f _ club
  refine ⟨a,Q,ha,cf,cl,c,?_⟩
  intro G g
  have a₂ := club.sub _ ha
  have h := segment_generic it a₂ c g
  let W := graph (cut_order it.orderOn c)
  have p := (r G ((meeting_iff _).mp g)).2.2
  obtain ⟨Z,o,j⟩ := p (extension W h) (checkInclusion W h) (filterObj W h)
    (fun q hq => (in_filter W h q).trans ⟨fun w => w.1,fun l => ⟨l,hq⟩⟩)
  refine ⟨h,Z,o,?_⟩
  intro x hx i hi' n hn
  exact (j x hx i hi' n hn).trans
    (digit_mem B (k _ (M.laws.omegaTwo_spec.1.1.1 _ a₂ _ hx)) g
      ((product_entry hi _ _).mpr ⟨hi',hn⟩)).symm

end IU13B2.Dyadic.Cross
