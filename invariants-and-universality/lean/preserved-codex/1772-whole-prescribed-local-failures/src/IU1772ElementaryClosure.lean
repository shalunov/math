import IU1772ElementaryBasis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem from_basis (W : Space N) (h : Arithmetic N n t)
    (um : U ∈ N) (pair : PairClosed U) (small : ∀ f, Reach.Bunch N n U f → f ∈ U)
    (om : O ∈ N) (o : Digits O) (env : Envs N O U A) (au : A ⊆ U)
    (v₀ : v ∈ A) (sc : Scripts N O C) (code : ∀ c ∈ C, ∃ φ, Encodes c φ)
    (all : ∀ φ, ∃ c ∈ C, Encodes c φ)
    (correct : CorrectChoice U A C F s H)
    (sub : Y ⊆ U) (k : Model U (basis N O U A H) (insert v n) Y) :
    ElementaryIn Y U := by
  have os := digits_sub W h o
  have oy : O ⊆ Y := fun _ p => k.1 (mem_insert_of_mem _ (os p))
  have pairs : PairClosed Y := fun _ l _ q =>
    k.2 _ (mem_insert _ _) _ l _ q _ (pair _ (sub l) _ (sub q))
      (rel_pair.mpr ⟨pair_mem_prod.mpr ⟨sub l,sub q⟩,pair _ (sub l) _ (sub q),rfl⟩)
  have add : ∀ x ∈ Y, ∀ f ∈ Y, Reach.Bunch N n U f → insert x f ∈ Y := by
    intro x l f q c
    have d := W.down um (sub l)
    have u := small _ (Reach.bunch_step W om o h.idx os c d (sub l))
    exact k.2 _ (mem_insert_of_mem _ (mem_insert _ _)) _ l _ q _ u
      (rel_pair.mpr ⟨pair_mem_prod.mpr ⟨sub l,sub q⟩,u,split_iff.mpr ⟨d,c.1,rfl⟩⟩)
  have p : Prepends O U A Y := by
    intro w wa wy x l
    obtain ⟨z,za,d⟩ := has_push W o om um env wa (sub l)
    refine ⟨_,za,k.2 _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))
      _ wy _ l _ (au za) ?_,d⟩
    exact rel_pair.mpr ⟨pair_mem_prod.mpr ⟨wa,sub l⟩,za,
      split_iff.mpr ⟨W.down env.1 wa,W.down um (sub l),d⟩⟩
  exact elementary o env sub p v₀ (k.1 (mem_insert _ _))
    (programs W um h.idx om o os sub oy pairs add sc code) all correct
    (k.2 H (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)))))

theorem elementary_basis (W : Space N) (h : Arithmetic N n t)
    (st : Stable N χ) (tc : t ∈ χ) (um : sectionH N χ ∈ N) (tables : Tables N (sectionH N χ)) :
    ∃ R ∈ N, (∀ r ∈ R, Single r) ∧ Below N R n ∧ ∃ X ∈ N, X ⊆ sectionH N χ ∧
      Below N X n ∧ n ⊆ X ∧
      ∀ Y, Y ⊆ sectionH N χ → Model (sectionH N χ) R X Y → ElementaryIn Y (sectionH N χ) := by
  obtain ⟨O,om,o,A,env,_,con,_,C,sc,code,all,_,_,_,_,_,_,_,_,_,_,H,hm,_,one,corr⟩ := tables
  have nc := st.1.1.1.1 _ tc _ h.nt
  have nu : n ⊆ sectionH N χ := fun _ m => st.2.2.1 (st.1.1.1.1 _ nc _ m)
  have os := digits_sub W h o
  obtain ⟨v,va,_⟩ := con _ (nu (os (o.mem 0)))
  have au := env_sub W h o st tc env
  obtain ⟨m,one',b⟩ := basis_small W h um om o env hm one
  have vm := W.down env.1 va
  refine ⟨_,m,one',b,_,insert_mem W vm h.idx.1,?_,
    below_insert W om o h.idx os h.idx.1 (identity_below W h.idx.1 (fun _ q => q)) vm,
    fun _ q => mem_insert_of_mem _ q,?_⟩
  · exact fun _ q => (mem_insert_iff.mp q).elim (fun k => k.symm ▸ au va) (fun k => nu k)
  exact fun _ l k => from_basis W h um st.2.2.2.2.1 (fun _ => Reach.bunch_in h.reg.1.1 nc st.2.2.2.1)
    om o env au va sc code all corr l k

end MixedBV.Ground.Relative.Native.Signed.Fusion.Elementary
end
