import IU1712FamiliesJoin
/-! Completing a partial roster and evaluating the resulting full public family. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)
include B in
theorem emptyAll (m : Arrow) (L : ZFSet.{u}) : Legal m N omega L L ∅ := by
  by_cases h : ∃ i, i ∈ L
  · exact emptyLegal m B.empty h
  refine ⟨⟨fun _ e => (notMem_empty _ e).elim,fun _ hx => (h ⟨_,hx⟩).elim⟩,
    fun _ hx => (h ⟨_,hx⟩).elim,?_⟩
  cases m with
  | ordinary | valency => rfl
  | forest =>
    rintro T _ sub _ ⟨i,hi,_⟩
    exact (h ⟨i,sub i hi⟩).elim

def Entry (N L F i g : ZFSet.{u}) : Prop :=
  ∃ H ∈ N, g = pair L H ∧
    (pair i H ∈ F ∨ (EmptySet H ∧ ∀ T ∈ N, pair i T ∉ F))

variable {A : Type (u+1)} {c : Env N A}
include U in
def entryTest {l f i g : A → ZFSet.{u}} (hl : Slot c l) (hf : Slot c f)
    (hi : Slot c i) (hg : Slot c g) :
    Test c (fun w => Entry N (l w) (f w) (i w) (g w)) :=
  Test.ex ((Test.pairIs U hl.up Slot.new hg.up).and
    ((Test.edge U hi.up Slot.new hf.up).or ((Test.EmptySet U Slot.new).and
      (Test.all (Test.edge U hi.up.up Slot.new hf.up.up).not))))

include U B in
theorem toPublic (hl : L ∈ N) (hi : I ∈ N) (hit : Code.RosterCovers m N omega L I) :
    PublicCover m N L I := by
  obtain ⟨F,hf,f,serve⟩ := hit
  obtain ⟨K,bank⟩ := U.power (U.prod hl hl)
  let C := prod ({L,L} : ZFSet) K
  have hc : C ∈ N := U.prod (U.double hl hl) bank.1
  have hv := two hl hf
  obtain ⟨R,hr,s,r⟩ := cutPairs U hi hc hv (d := Entry N L F)
    (entryTest U (parameter hv 0).up.up (parameter hv 1).up.up Slot.new.up Slot.new)
  have bound (H : ZFSet.{u}) (hh : H ∈ N) (d : Legal m N omega L L H) : pair L H ∈ C :=
    pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),
      (bank.2 _).mpr ⟨hh,fun _ k => mem_prod.mpr (d.1.1 _ k)⟩⟩
  have old (i H : ZFSet.{u}) (p : pair i H ∈ F) : Relative.At N R i L H := by
    obtain ⟨h',hh,d⟩ := family_entry f p
    exact ⟨_,U.pairing hl hh,rfl,(r _ _).mpr ⟨h',bound _ hh d,H,hh,rfl,.inl p⟩⟩
  have row (i : ZFSet.{u}) (h' : i ∈ I) :
      ∃ H ∈ N, Relative.At N R i L H ∧ Legal m N omega L L H := by
    by_cases p : ∃ H ∈ N, pair i H ∈ F
    · obtain ⟨H,hh,e⟩ := p
      exact ⟨H,hh,old _ _ e,(family_entry f e).2.2⟩
    · have d := emptyAll B m L
      exact ⟨∅,B.empty,⟨_,U.pairing hl B.empty,rfl,(r _ _).mpr
        ⟨h',bound _ B.empty d,_,B.empty,rfl,.inr
          ⟨by rintro ⟨x,hx,_⟩; exact notMem_empty _ hx,fun t ht e => p ⟨t,ht,e⟩⟩⟩⟩,d⟩
  refine ⟨R,hr,⟨⟨C,hc,s,?_⟩,?_⟩,?_⟩
  · intro i h'
    obtain ⟨_,_,⟨g,_,_,p⟩,_⟩ := row i h'
    refine ⟨g,p,?_⟩
    intro t q
    obtain ⟨_,_,H,hh,rfl,a⟩ := (r _ _).mp q
    obtain ⟨_,_,J,hj,rfl,b⟩ := (r _ _).mp p
    apply congrArg (pair L)
    rcases a with a|a <;> rcases b with b|b
    · exact f.2 _ h' _ hh _ hj a b
    · exact (b.2 _ hh a).elim
    · exact (a.2 _ hj b).elim
    · exact (emptyEq a.1).trans (emptyEq b.1).symm
  · intro i h'
    obtain ⟨H,hh,p,d⟩ := row i h'
    exact ⟨L,hl,H,hh,p,hostIff.mpr (full U B hl hh d)⟩
  intro X hX D hd g
  obtain ⟨T,ht,t,E,he,k⟩ := normalize U B hl hX hd g
  obtain ⟨i,h',H,hh,p,Q,hq,w⟩ := serve T ht t
  obtain ⟨W,hw,v⟩ := composeMap U hX hl hl he hq k w
  have d := ((legalIff U B m hl hX hd).mp g).1.1
  obtain ⟨A,ha,a⟩ := encodeMap U B hX hd hl hh d (family_entry f p).2.2.1 hw v
  exact ⟨i,h',L,hl,H,hh,A,ha,old _ _ p,a⟩

include U B in
theorem familiesIff (m : Arrow) (hl : L ∈ N) (hi : I ∈ N)
    (bank : Pow N (prod L L) K) (list : Listed N K) :
    PublicCover m N L I ↔ Code.RosterCovers m N omega L I :=
  ⟨toRoster U B hl hi bank list,toPublic U B hl hi⟩

theorem genericFamilies {M : ZFSet.{u}} {P : InternalForcing M} {G : Set P.Conditions}
    (b : GroundZF M) (g : Generic P G) (ac : OrdinalChoice M)
    (fr : FiniteFrame (extension P G)) (m : Arrow) (hl : L ∈ M) (hi : I ∈ extension P G) :
    PublicCover m (extension P G) L I ↔ Code.RosterCovers m (extension P G) omega L I := by
  obtain ⟨_,bank,k⟩ := listedPower b g ac ((ground_space P b).prod hl hl)
  exact familiesIff (generic_space b g) fr m
    (ground_subset_extension P (b.basic.checkFragment P) g hl) hi bank k

end IU1712.Join
end
