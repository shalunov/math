import IU1772Criteria
/-! §17.7.2. Interpretation theorem for the actual product. The external minima and the model-relative tests are separate. This theorem does not assert the internal spectrum or existence of a model. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative
open IUActualGroundForcing ZFSet
variable {M : ZFSet.{u}} (P : InternalForcing M)


section Obstruction
variable {N X Y : ZFSet.{u}} (U : Space N)

include U in
theorem EqualSize.reverse (hx : X ∈ N) (hy : Y ∈ N) (e : EqualSize N X Y) :
    ∃ K ∈ N, Injects Y X K := by
  obtain ⟨F,hf,inj,onto⟩ := e
  obtain ⟨L,hL,l⟩ := flip U hy hx hf
  have hv : Params N (fun _ => L) := fun _ => hL
  obtain ⟨K,hK,k⟩ := select U (U.prod hy hx) hv (Test.mem input (parameter hv 0))
  have domain : K ⊆ prod Y X := fun z hz => ((k z).mp hz).1
  have h (a b : ZFSet.{u}) : pair a b ∈ K ↔ a ∈ Y ∧ b ∈ X ∧ pair b a ∈ F := by
    rw [k,pair_mem_prod,← l]
    exact and_iff_right_of_imp (fun he => (pair_mem_prod.mp (by
      obtain ⟨ha,hb,_⟩ := (l a b).mp he
      exact pair_mem_prod.mpr ⟨ha,hb⟩)))
  refine ⟨K,hK,⟨domain,?_⟩,?_⟩
  · intro y ey
    obtain ⟨x,ex,k⟩ := onto y ey
    refine ⟨x,(h y x).mpr ⟨ey,ex,k⟩,fun t ht => ?_⟩
    exact inj.2 _ _ _ ((h _ _).mp ht).2.2 k
  · intro a b y ha hb
    obtain ⟨_,ey,u⟩ := (h _ _).mp ha
    exact (inj.1.2 y ey).unique u ((h _ _).mp hb).2.2

open Cardinal Order
variable {Q : Type u} [Preorder Q] {T : Stage Q} {G : Set T.forcing.Conditions}
    (B : GroundZF T.M) (hG : Generic T.forcing G)

include B hG in
theorem incompatible_power {ν : Cardinal.{u}} (gch : (2 : Cardinal) ^ ν = succ ν)
    (hη : ord (succ (succ ν)).ord ∈ extension T.forcing G) :
    ¬ PowerSize (extension T.forcing G) (ord ν.ord) (ord (succ (succ ν)).ord) := by
  rintro ⟨Y,hY,pow,e⟩
  have W := generic_space B hG
  obtain ⟨K,hK,k⟩ := EqualSize.reverse W hY hη e
  apply no_checked_jump gch T G
  refine ⟨Y,⟨hY,?_⟩,K,hK,k⟩
  intro z hz
  rw [pow z hz]
  exact ⟨fun h t _ ht => h t ht,fun h t ht => h t (W.down hz ht) ht⟩


end Obstruction

variable {P} {G : Set P.Conditions} (B : GroundZF M) (hG : Generic P G)

theorem code_exists {x : ZFSet.{u}} (hx : x ∈ extension P G) : ∃ a : Code P, a.get G = x := by
  obtain ⟨y,hy,ny,rfl⟩ := (mem_extension P G x).mp hx
  exact ⟨⟨y,hy,ny⟩,rfl⟩

def CodedMinimum (B : GroundZF M) (G : Set P.Conditions) (k : Kind) (r t : Code P) :=
  (∃ I A F : Code P, EqualSize (extension P G) (I.get G) (t.get G) ∧
    F.get G ∈ (Code.winning B k r I A).get G) ∧
  ∀ I A F : Code P, F.get G ∈ (Code.winning B k r I A).get G →
    Below (extension P G) (t.get G) (I.get G)

include hG in
theorem coded_minimum (k : Kind) (r t : Code P) :
    Minimum (extension P G) k (r.get G) (t.get G) ↔ CodedMinimum B G k r t := by
  constructor
  · rintro ⟨⟨i,hi,f,hf,sz,win⟩,lo⟩
    obtain ⟨I,rfl⟩ := code_exists hi
    obtain ⟨F,rfl⟩ := code_exists hf
    obtain ⟨A,w⟩ := (Code.all_families B k r I hG _).mp ⟨hf,win⟩
    refine ⟨⟨I,A,F,sz,w⟩,?_⟩
    intro i a f h
    exact lo _ (i.mem G) _ (f.mem G) ((Code.winning_get B k r i a hG _).mp h).2.1
  · rintro ⟨⟨I,A,F,sz,win⟩,lo⟩
    refine ⟨⟨_,I.mem G,_,F.mem G,sz,((Code.winning_get B k r I A hG _).mp win).2.1⟩,?_⟩
    intro i hi f hf w
    obtain ⟨i,rfl⟩ := code_exists hi
    obtain ⟨f,rfl⟩ := code_exists hf
    obtain ⟨a,h⟩ := (Code.all_families B k r i hG _).mp ⟨hf,w⟩
    exact lo i a f h

variable {Q : Type u} [Preorder Q]
structure Semantics (T : Stage Q) (b : GroundZF T.M) {H : Set T.forcing.Conditions}
    (g : Generic T.forcing H) : Prop where
  ground : Space T.M
  generic : Space (extension T.forcing H)
  ordinals : Height T.M → ∀ r ∈ extension T.forcing H, OrdinalSet r → r ∈ T.M
  preservation : Preserves T.M (extension T.forcing H) ↔ ¬ Forbidden b T.forcing H
  target : ∀ {D L V S R E J : ZFSet.{u}} (hd : D ∈ T.M), L ∈ T.M → ∀ hv : V ∈ T.M,
    Scale T.M D L V → ∀ t : Table T.M D L V S R E J,
    (Preserves T.M (extension T.forcing H) ∧ Scale (extension T.forcing H) D L V ∧
      Table (extension T.forcing H) D L V S R E J ∧ Display (extension T.forcing H) D V J) ↔
    (¬ Forbidden b T.forcing H ∧ ∃ p ∈ H, Force T.forcing p
      (triple (Code.old b T.forcing hd) (Code.old b T.forcing hv)
        (Code.old b T.forcing t.selected.1)) (displayCode (ground_space T.forcing b)))
  powers : ∀ x : Code T.forcing, Pow (extension T.forcing H) (x.get H) ((Code.power b x).get H)
  count : ∀ X ∈ T.M, ∃ A, Pow T.M (prod X T.forcing.carrier) A ∧
    ∃ Y, Pow (extension T.forcing H) X Y ∧ ∃ R ∈ extension T.forcing H, Onto A Y R
  sequences : ∀ x y : Code T.forcing, Sequences (extension T.forcing H)
    (x.get H) (y.get H) ((Code.seq b x y).get H)
  cofinal : ∀ D ∈ T.M, ∀ R ∈ T.M, Nonvoid R → ∀ F ∈ extension T.forcing H, Cofinal D R F →
    ∃ L ∈ T.M, Cofinal (prod D T.forcing.carrier) R L
  cardinals : ∀ D ∈ T.M, ∀ R ∈ T.M, Nonvoid R → ∀ F ∈ extension T.forcing H, Injects R D F →
    ∃ L ∈ T.M, Onto (prod D T.forcing.carrier) R L
  families : ∀ k (r I A : Code T.forcing) F,
    F ∈ (Code.hosted b k r I A).get H ↔ F ∈ extension T.forcing H ∧
      Hosts (extension T.forcing H) k (r.get H) (I.get H) F ∧
      Bound (extension T.forcing H) (I.get H) F (A.get H)
  minima : ∀ k (r t : Code T.forcing),
    let m := Minimum (extension T.forcing H) k (r.get H) (t.get H)
    let φ := minCode (ground_space T.forcing b) k
    (m ↔ CodedMinimum b H k r t) ∧
    (Local g (atNames g b (readCodes r t t)) φ ↔ m) ∧
    (m ↔ ∃ p ∈ H, Force T.forcing p (Code.args r t) φ)

theorem semantics (T : Stage Q) (b : GroundZF T.M) {H : Set T.forcing.Conditions}
    (g : Generic T.forcing H) : Semantics T b g := by
  refine ⟨ground_space T.forcing b,generic_space b g,
    fun ht _ hr => no_new_ordinals ht hr,preservation_iff b g,
    fun {_ _ _ _ _ _ _} => target_iff b g,
    fun _ => Code.power_get b _ g,?_,
    fun _ _ => Code.seq_get b _ _ g,fun _ hd _ hr hn _ hf => cofinal_cover _ b g hd hr hn hf,
    fun _ hd _ hr hn _ hf => injection_cover _ b g hd hr hn hf,
    fun k r i a => Code.hosted_get b k r i a g,
    fun k r t => ⟨coded_minimum b g k r t,minimum_matches g b r t k⟩⟩
  intro X hx
  obtain ⟨A,ha,C,hc⟩ := power_names T.forcing b hx
  exact ⟨A,ha,C.get H,hc g⟩

open Cardinal Order EastonGround EastonBV SparseSpectrum MixedSupport MixedSupport.Gate
variable {κ : Cardinal.{u}}

theorem site_eta {A : GroundScale κ 0} (d : ∀ i, Factor (A.ν i))
    {M : ZFSet.{u}} (h : Contains (ProductOrder d) M) (i : Index κ) :
    ord (succ (succ (A.ν i))).ord ∈ M := by
  classical
  let p : ProductOrder d := fun j => Classical.choice (d j).nonempty
  have onto : Function.Surjective (fun q : ProductOrder d => q i) :=
    fun y => ⟨Function.update p i y,Function.update_self _ _ _⟩
  have le := mk_le_of_surjective onto
  rw [(d i).size] at le
  rcases le.eq_or_lt with eq|lt
  · have hv := h.carrier
    rw [standard_carrier] at hv
    rwa [eq]
  · exact h.ordinal lt

theorem uni_val_mixed_interpretation
    (gch : ∀ a : Cardinal.{u}, ℵ₀ ≤ a → (2 : Cardinal) ^ a = succ a)
    (hκ : κ.IsSingular) (ν : Index κ → Cardinal.{u})
    (reg : ∀ i, (ν i).IsRegular) (below : ∀ i, ν i < κ)
    (cof : ∀ b < κ, ∃ i, b < ν i)
    (first : ∀ i, (∀ j, i ≤ j) → κ.ord.cof < ν i)
    (space : Spacing ν) (S : Set (Index κ)) :
    ∃ A : GroundScale κ 0, A.ν = ν ∧ ∃ d, OnSites A S gch d ∧
      PrintedDisplays A S d ∧ Details A S d ∧ GateConclusions A S gch d ∧
      Simultaneous A S gch d ∧ OriginalSources A S gch d ∧ InternalDisplays A S d ∧
      ∀ (M : ZFSet.{u}) (h : Contains (ProductOrder d) M) (b : GroundZF M),
        (∀ D L (a : Hyp M D L), Program (stage h) b D L a) ∧
        ∀ (G : Set (stage h).forcing.Conditions) (g : Generic (stage h).forcing G),
          Actual (stage h) g ∧ NamedAt A S (stage h) g ∧
          (∀ i, Gap (ProductOrder d) (stage h) g (A.ν i)) ∧ Semantics (stage h) b g ∧
          ∀ i, ¬ PowerSize (extension (stage h).forcing G) (ord (A.ν i).ord)
            (ord (succ (succ (A.ν i))).ord) := by
  obtain ⟨A,e,d,o,p,q,r,s,t,u,h⟩ :=
    uni_val_mixed_ground gch hκ ν reg below cof first space S
  refine ⟨A,e,d,o,p,q,r,s,t,u,?_⟩
  intro M l b
  refine ⟨fun _ _ a => program b a,?_⟩
  intro G g
  obtain ⟨a,n,gap⟩ := h M l b.basic G g
  refine ⟨a,n,gap,semantics _ b g,fun i => ?_⟩
  exact incompatible_power b g (gch _ (A.regular i).aleph0_le)
    (a.ground (site_eta d l i))

end MixedBV.Ground.Relative
end
