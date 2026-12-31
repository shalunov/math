import MartinLR.ShiftRanks

/-! The lower index returns canonical prefix codes. The upper index
returns an entire ordering at each length. A single internal bound is
part of the data fixed on a positive section. -/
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
open FirstJump.Internal.Shifted (regularVarD nearFullD DefCollection Selected InCollection select_degree)
variable {Z U T L R : Γ → Real M} {I : Γ → N M} {G : Γ → Fn M}

def RankRun (b B m t v : Real M) (i : N M) (s r : Real M) (g : Fn M) :=
  Finite.Implements (join v s) (lo i) (Cyl r) ∧
  MartinLof (jump (join (present b B t) s)) r ∧
  Finite.Implements (join (present b B s) m) (lo (hi i)) g ∧
  (∀ n, Weighted.Ordering n (g n)) ∧
  Weighted.Summable (Weighted.universal (join (present b B t) s)) r g (hi (hi i))

def RankRow (b B m t v : Real M) (i : N M) (s : Real M) :=
  Regular B s ∧ ∃ (r : Real M) (g : M.obj), RankRun b B m t v i s r (val M g)

theorem runD (x : RV C X) (i : Num C I) (g : FnV C G) :
    IU823FO.D C (fun z => Finite.Implements (X z) (I z) (G z)) := by
  apply D.allN; apply D.allN
  let n := (Num.norm (V.last C)).up
  let w := Num.norm (V.last C.up)
  exact (Program.evalD x.up.up i.up.up n w).iff ((g.up.up.call n).eq w)

theorem rowRunD (a : RV C X) (c : RV C Y) (h : RV C Z) (t : RV C T)
    (v : RV C U) (i : Num C I) (s : RV C L) (r : RV C R) (g : FnV C G) :
    IU823FO.D C (fun z => RankRun (X z) (Y z) (Z z) (T z) (U z)
      (I z) (L z) (R z) (G z)) := by
  let x := (presentVarD a c t).join s
  let n := Num.norm (V.last C)
  have w : FnV C (fun z => Cyl (R z)) := cylD r.up n
  apply D.and (runD (v.join s) i.lo w)
  apply D.and (mlD (jumpD x) r)
  apply D.and (runD ((presentVarD a c s).join h) i.hi.lo g)
  apply D.and
  · apply D.allN
    exact Weighted.orderingD n (g.up.call n)
  exact Weighted.summableD x r g i.hi.hi

theorem rankRowD (a : RV C X) (c : RV C Y) (h : RV C Z) (t : RV C T)
    (v : RV C U) (i : Num C I) (s : RV C L) :
    IU823FO.D C (fun z => RankRow (X z) (Y z) (Z z) (T z) (U z) (I z) (L z)) := by
  apply D.and (regularVarD c s)
  apply D.exR
  apply D.ex
  let g : FnV C.up.up (fun z => val M z.2) :=
    Num.val (V.last C.up).up (Num.norm (V.last _))
  exact rowRunD a.up.up c.up.up h.up.up t.up.up v.up.up i.up.up s.up.up
    (RV.view (V.last C)).up g

theorem row_exists (d : Regular B s) (u : ReadsRank b B m t v s) :
    ∃ i, RankRow b B m t v i s := by
  obtain ⟨r,l,q,G,h,a,c,w⟩ := u
  have pc : Computes (bit (join v s)) (Cyl r) :=
    Computes.tab (r:=fun _ => bit r) ident (Computes.ap l ident.right)
  obtain ⟨e,x⟩ := Finite.compile pc
  obtain ⟨j,y⟩ := Finite.compile h
  obtain ⟨g,rfl⟩ := h.1.repr
  refine ⟨cp e (cp j c),d,r,g,?_⟩
  simp only [RankRun,lo_cp,hi_cp]
  exact ⟨x,q,y,a,w⟩

theorem row_program (ad : AD M) {o : Recovery.AddressOrder M} (p : Coordinates B)
    (a : Pooled o b B m) (e : F (present b B t) = degree v)
    (h : AE (fun s => CanShift F b B m s t)) :
    ∃ i w, NearFull (RankRow b B m t v i) w := by
  obtain ⟨c,_,u⟩ := (pool_mark p a).2
  apply Recovery.positive_program ad
    (fun i s => rankRowD (RV.const b) (RV.const B) (RV.const m) (RV.const t) (RV.const v) i s) u
  exact ((regular_ae p).both h).mono fun _ z _ => row_exists z.1 (z.2.read e)

end MartinLR
