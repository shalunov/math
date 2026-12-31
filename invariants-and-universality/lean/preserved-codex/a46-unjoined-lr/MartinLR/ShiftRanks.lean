import MartinLR.PooledOrder

/-! Swap the input weights and the output computations separately.
The jump randomness after swapping comes from preservation at the
joined input. It requires no randomness claim about a chosen diagonal. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
open FirstJump.Internal.Shifted (AE Regular Names present ShiftEq AdjoinsAE NearFull)
open RR.Internal.Chart RR.Internal.Consumer
variable {b s v : Real M} {i j n w : N M}
open FirstJump.Internal.Shifted (Adjoins fair_adjoining joined_shift regular_ae joined_presentations
  presentD presentVarD regularD random_adjoin ae_swap BiRegion)
open Weighted (Ranked FiniteCost)

def ReadsRank (b B m t v s : Real M) :=
  ∃ r, TLe r (join v s) ∧ MartinLof (jump (join (present b B t) s)) r ∧
    Ranked (join (present b B t) s) (join (present b B s) m) r

def CanShift (F : Real M → M.obj) (b B m s t : Real M) :=
  ∃ v, F (present b B t) = degree v ∧ ReadsRank b B m t v s

theorem canShiftD (f : DegreeMap F) (b B m : Real M) : BiRegion M (CanShift F b B m) := by
  intro Γ C S T s t
  apply D.exR
  let v := RV.view (V.last C)
  apply D.and ((f.1.graph (presentD b B t.up)).eq (V.degree v))
  apply D.exR
  let r := RV.view (V.last C.up)
  let y := (presentD b B t.up.up).join s.up.up
  exact (D.TLe r (v.up.join s.up.up)).and ((mlD (jumpD y) r).and
    (Weighted.rankedD y ((presentD b B s.up.up).join (RV.const m)) r))

theorem CanShift.read (h : CanShift F b B m s t) (e : F (present b B t) = degree v) :
    ReadsRank b B m t v s := by
  obtain ⟨a,g,r,d,u,l⟩ := h
  have z := ((degree_eq _ _).mp (g.symm.trans e)).1
  exact ⟨r,d.trans (join_le (z.trans (join_l _ _)) (join_r _ _)),u,l⟩

theorem transport_rank (f : DegreeMap F) (p : Coordinates B) (hs : Regular B s)
    (ht : Regular B t) (a : FirstJump.Internal.Above F (join (present b B t) s))
    (u : Preserves F (join (present b B t) s)) (j : Adjoins F (present b B s) t)
    (q : ShiftEq F b B s t) (e : F (present b B s) = degree A)
    (l : TLe r A) (d : MartinLof (join (present b B s) t) r)
    (g : Ranked (join (present b B s) t) (join (present b B s) m) r) :
    CanShift F b B m s t := by
  have eq := joined_presentations p hs ht b
  have le := ((degree_eq _ _).mp eq).2
  have out := (f.2.2 _ _ eq).symm.trans (j A e)
  have y := l.trans (join_l A t)
  have rand := u.jump_random out (above_rep a out) y (random_down le d)
  obtain ⟨v,w⟩ := f.2.1 (present b B t)
  exact ⟨v,w,r,y.trans ((degree_eq _ _).mp (q A v e w)).1,rand,g.lower le⟩

/-- The stream and orderings may depend on the original shift s. The
new tape t is chosen only after the ordering code is fixed. -/
theorem fresh_shift (ad : AD M) (dc : DC M) (f : DegreeMap F) (growth : OnCone (Raises F))
    (p : OnCone (Preserves F)) (k : Full K)
    (q : OnCone (fun x => TLe K x ∧ FreshAt K F x)) :
    OnCone (fun b => ∀ B, Coordinates B → ∀ m, Pooled (suffixOrder k) b B m →
      AE (fun t => AE (fun s => CanShift F b B m s t))) := by
  obtain ⟨z,h⟩ := onCone_inter (onCone_inter (strict_above growth) p)
    (onCone_inter q (onCone_inter (fair_adjoining ad dc f growth) (joined_shift ad dc f growth)))
  refine ⟨z,fun b l B c m g => ?_⟩
  apply ae_swap ad (canShiftD f b B m)
  have o := pool_degree k (h b l).2.1.1 c g
  apply (o.both ((h b l).2.2.2 B c)).mono
  rintro s ⟨⟨hs,dm⟩,q₀⟩
  have ls : TLe z (present b B s) := l.trans (join_l _ _)
  obtain ⟨r,d,_,dl,G,i,y,_,w⟩ := (h _ ls).2.1.2
  obtain ⟨A,e⟩ := f.2.1 (present b B s)
  have j := Computes.trans ((degree_eq _ _).mp dm).2 i
  have cost : AE (fun t => FiniteCost (join (present b B s) t) r G) := w
  apply (q₀.both ((regular_ae c).both
    (((h _ ls).2.2.1).both ((random_adjoin d).both cost)))).mono
  rintro t ⟨v,ht,a,b₁,b₂⟩
  have lt : TLe z (join (present b B t) s) :=
    l.trans ((join_l b _).trans (join_l _ _))
  exact transport_rank f c hs ht (h _ lt).1.1 (h _ lt).1.2 a v e (dl _ e) b₁ ⟨G,j,y,b₂⟩

end MartinLR
