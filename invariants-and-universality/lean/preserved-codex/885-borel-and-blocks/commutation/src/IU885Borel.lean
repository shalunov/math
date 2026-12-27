import IU885Choice
import IU851Compare

/-! Comparison with the original Borel algebra used by the internal
zero–one criterion. Every prefix-open set is a countable union in M,
indexed by the finite word addresses proved injective above. -/

namespace InvariantsUniversality.Internal884.Q885
open ZF InvariantsUniversality.Internal884.Bind
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {R U S T A B X x w i j n V z : M}

local instance provider (M : Type u) [lang.Structure M] [ZF M] : IU845.L.Structure M :=
  IU851.Join.membership845 (model M)

theorem graph845 {f : M} (g : MapOn f A B) : IU845.MapOn A B f := by
  refine ⟨g.1,fun x hx => ?_⟩
  obtain ⟨v,y⟩ := g.2.1 _ hx
  exact ⟨v,y,fun _ h => g.2.2 _ _ _ h y⟩

def Part (U w x : M) :=
  ∃ n r, n ∈ₘ ωₘ ∧ Tape r ∧ Path ∅ₘ ∅ₘ r n w ∧ Forced n r U ∧ Agree n r x
def Piece (U w B : M) := ∀ x, x ∈ₘ B ↔ Tape x ∧ Part U w x

theorem piece_in (s : IU845.Sigma ωₘ (power ωₘ) S)
    (h : ∀ n r B, n ∈ₘ ωₘ → r ∈ₘ power ωₘ → IU845.Cylinder (power ωₘ) n r B → B ∈ₘ S)
    (e : Piece U w B) : B ∈ₘ S := by
  by_cases l : ∃ x, x ∈ₘ B
  · obtain ⟨x,t⟩ := l
    obtain ⟨_,n,r,m,v,p,q,_⟩ := (e x).mp t
    apply h n r B m (power_spec.mpr v)
    intro y
    change y ∈ₘ B ↔ y ∈ₘ power ωₘ ∧ Agree n r y
    rw [e,power_spec]
    refine and_congr_right fun _ => ⟨?_,fun a => ⟨_,_,m,v,p,q,a⟩⟩
    rintro ⟨j,z,k,_,d,_,a⟩
    obtain ⟨_,_,rfl,g⟩ := path_inj p d m k
    exact g.trans a
  · exact s.2.2.1 _ B s.2.1 fun y =>
      iff_of_false (fun a => l ⟨_,a⟩) (fun a => a.2 a.1)

set_option maxHeartbeats 5300000 in
theorem open_borel (o : OpenBits ωₘ U) : IU845.Borel ωₘ (power ωₘ) U := by
  refine ⟨o.1,fun S s h => ?_⟩
  have ht (w : M) (_ : w ∈ₘ ωₘ) : ∃ B, B ∈ₘ S ∧ Piece U w B := by
    obtain ⟨B,t⟩ := separation (power ωₘ) (Part U w) (by iu884_formula)
    have e : Piece U w B := fun _ => (t _).trans (and_congr_left fun _ => power_spec)
    exact ⟨B,piece_in s h e,e⟩
  have hu (w : M) (_ : w ∈ₘ ωₘ) (B V : M) (p : Piece U w B) (q : Piece U w V) : B = V :=
    ZF.ext fun x => (p x).trans (q x).symm
  obtain ⟨f,g,u⟩ := graph_of (Piece U) (by iu884_formula) ht hu
  apply s.2.2.2 f U (graph845 g)
  intro x
  constructor
  · intro l
    obtain ⟨n,b,y⟩ := o.prefix l
    obtain ⟨w,v,p⟩ := path_exists x n b
    obtain ⟨B,d⟩ := g.2.1 w v
    have t := power_spec.mp (o.1 x l)
    exact ⟨w,B,d,((((u _ _).mp d).2 x).mpr ⟨t,n,x,b,t,p,y,fun _ _ => Iff.rfl⟩)⟩
  · rintro ⟨w,B,d,y⟩
    obtain ⟨t,_,_,_,_,_,q,l⟩ := (((u w B).mp d).2 x).mp y
    exact q _ t l

def Relative (C U V : M) := ∀ x, x ∈ₘ V ↔ x ∈ₘ C ∧ ¬x ∈ₘ U

theorem complement_list (a : Layers A T) (s : IU845.Sigma ωₘ (power ωₘ) S)
    (h : ∀ n r B, n ∈ₘ ωₘ → r ∈ₘ power ωₘ → IU845.Cylinder (power ωₘ) n r B → B ∈ₘ S) :
    ∃ f, MapOn f ωₘ S ∧ ∀ i V, edge f i V ↔ ∃ U, edge T i U ∧ Relative (power ωₘ) U V := by
  let P := fun i V => ∃ U, edge T i U ∧ Relative (power ωₘ) U V
  have ht (i : M) (hi : i ∈ₘ ωₘ) : ∃ V, V ∈ₘ S ∧ P i V := by
    obtain ⟨U,q⟩ := a.1.2.1 _ hi
    obtain ⟨V,d⟩ := separation (power ωₘ) (fun x => ¬x ∈ₘ U) (by iu884_formula)
    have u := (open_borel (a.2 i U q).1.1).2 S s h
    exact ⟨V,s.2.2.1 U V u d,U,q,d⟩
  have hu (i : M) (_ : i ∈ₘ ωₘ) (V W : M) (v : P i V) (w : P i W) : V = W := by
    obtain ⟨_,t,q⟩ := v
    obtain ⟨_,t',q'⟩ := w
    obtain rfl := a.1.2.2 _ _ _ t t'
    exact ZF.ext fun _ => (q _).trans (q' _).symm
  obtain ⟨f,g,e⟩ := graph_of P (by iu884_formula) ht hu
  refine ⟨f,g,fun i V => (e i V).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,p,_⟩
  exact (a.1.val p).1

def Hull (T B : M) :=
  ∀ x, x ∈ₘ B ↔ Tape x ∧ ∀ i U, edge T i U → x ∈ₘ U

theorem borel_hull (a : Layers A T) (b : Hull T B) : IU845.Borel ωₘ (power ωₘ) B := by
  refine ⟨fun _ h => power_spec.mpr ((b _).mp h).1,fun S s h => ?_⟩
  obtain ⟨f,g,e⟩ := complement_list a s h
  obtain ⟨D,q⟩ := separation (power ωₘ) (fun x => ¬x ∈ₘ B) (by iu884_formula)
  have v : D ∈ₘ S := by
    apply s.2.2.2 f D (graph845 g)
    intro x
    constructor
    · intro l
      obtain ⟨t,k⟩ := (q _).mp l
      by_contra bad
      apply k
      refine (b _).mpr ⟨power_spec.mp t,fun i U p => ?_⟩
      obtain ⟨V,d⟩ := g.2.1 _ (a.1.val p).1
      obtain ⟨_,z,r⟩ := (e i V).mp d
      obtain rfl := a.1.2.2 _ _ _ p z
      exact Classical.byContradiction fun m => bad ⟨_,_,d,(r _).mpr ⟨t,m⟩⟩
    · rintro ⟨i,V,d,l⟩
      obtain ⟨_,z,r⟩ := (e i V).mp d
      obtain ⟨t,m⟩ := (r x).mp l
      exact (q _).mpr ⟨t,fun k => m (((b _).mp k).2 _ _ z)⟩
  apply s.2.2.1 D B v
  intro x
  exact ⟨fun m => ⟨power_spec.mpr ((b _).mp m).1,fun p => ((q _).mp p).2 m⟩,
    fun l => Classical.byContradiction fun m => l.2 ((q _).mpr ⟨l.1,m⟩)⟩

theorem null_hull (ad : AD M) (s : Sub A (power ωₘ))
    (u : FairNull ωₘ (fun x => x ∈ₘ A)) :
    ∃ T B, Layers A T ∧ Hull T B ∧ IU845.Borel ωₘ (power ωₘ) B ∧
      Sub A B ∧ FairNull ωₘ (fun x => x ∈ₘ B) := by
  obtain ⟨T,a⟩ := layers ad s u
  obtain ⟨B,e⟩ := separation (power ωₘ) (fun x => ∀ i U, edge T i U → x ∈ₘ U) (by iu884_formula)
  have b : Hull T B := fun _ => (e _).trans (and_congr_left fun _ => power_spec)
  refine ⟨T,B,a,b,borel_hull a b,fun x t => (e _).mpr
    ⟨s _ t,fun _ _ l => (a.2 _ _ l).2 _ t⟩,fun k hk => ?_⟩
  obtain ⟨U,l⟩ := a.1.2.1 k hk
  obtain ⟨o,c⟩ := (budget_iff U k).mp (a.2 _ _ l).1
  exact ⟨U,o,fun _ _ t => ((b _).mp t).2 _ _ l,c⟩

end InvariantsUniversality.Internal884.Q885
