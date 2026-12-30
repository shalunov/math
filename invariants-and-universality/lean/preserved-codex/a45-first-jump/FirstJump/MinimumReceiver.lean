import FirstJump.ReadbackInternal
import FirstJump.Minima.Internal
import FirstJump.AD

/-! Relate model trees, random minima and both presentations of the
forward criteria in the actual monograph model. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Cubical (rank rank_grow)
open FirstJump.AttainmentInternal
noncomputable section
namespace FirstJump.MinimumReceiver
universe u
variable {M : Model.{u}} {x y z L : Real M} {A : Real M → Prop}
open Classical Computes
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem swap (M : Model.{u}) : SwapRandomness M :=
  fun _ _ _ h k => Minima.Internal.vanLambalgen_rev.mp
    (Minima.Internal.vanLambalgen.mpr ⟨h,k⟩)

/-- Only valid level words are read, even if other words have redundant
numerical names for the same clopen set. -/
theorem tree (v : TLe L x) (h : TreeOf A L) : Minima.Internal.EffectivelyClosed x A := by
  have c : Check (bit x) (fun i => Level (lo (hi i)) (hi i) ∧ bit L (hi i) = 0) :=
    (levelPC ident.right.left ident.right).both (Check.eq (Computes.ap v ident.right) (kon 0))
  obtain ⟨U,g,p⟩ := check_real c
  have q (w) : Mark U 0 w ↔ Level (lo w) w ∧ bit L w = 0 := by
    simpa only [Mark,hi_cp] using p (cp 0 w)
  refine ⟨U,g,fun r => (h r).trans ⟨?_,?_⟩⟩
  · rintro u ⟨w,j,k⟩
    obtain ⟨⟨a,e⟩,b⟩ := (q w).mp j
    have d : w = Cyl r (lo w) := e.trans (cyl_eq (agreeCyl (by rw [← e];exact k)))
    exact nz ((u (lo w)).symm.trans ((congrArg (bit L) d.symm).trans b))
  intro t n
  exact (Minima.Internal.bit_cases L _).resolve_left fun b =>
    t ⟨_,(q _).mpr ⟨by rw [Cyl,lo_tab];exact ⟨r,rfl⟩,b⟩,own r n⟩

theorem minimum (u : Least A z) (v : TLe L x) (h : TreeOf A L) (r : MartinLof x z) :
    Minima.Internal.RandomMinimum x z := by
  refine ⟨r,A,tree v h,u.1,fun y a i p e => ?_⟩
  exact (Minima.Internal.bit_cases y i).resolve_left fun d =>
    nz (e.symm.trans (u.2 _ y a i (next i) p d))

theorem rank_upper (z : Real M) (i n : N M) :
    stretch (rank z i) n ≤ stretch (S (rank z n)) i := by
  rcases total i n with l|l
  · exact ll (Minima.Internal.rank_mono z l) (stretch_mono i (.inr (next _)))
  obtain ⟨d,rfl⟩ := apart (show n ≤ i from .inr l)
  rw [stretch_assoc,stretch_swap _ n d]
  exact stretch_mono _ (.inr (rank_grow z (next _) d))

theorem leftCE (l : Minima.Internal.LeftCE x z) : Internal.LeftCE x z := by
  obtain ⟨a,c,_,g,s,t⟩ := l
  refine ⟨fun i => cp i (a i),ident.pair c,?_,?_,?_⟩
  · simpa only [lo_cp,hi_cp] using g
  · intro i n
    rw [lo_cp,hi_cp]
    obtain ⟨j,k⟩ := s i
    apply cancel_stretch (n:=j)
    rw [stretch_swap _ n j,stretch_swap _ i j]
    exact ll (stretch_mono _ k) (by
      rw [stretch_swap (rank z j)]
      exact stretch_mono _ (rank_upper z j n))
  intro n
  obtain ⟨i,k⟩ := t n
  refine ⟨i,?_⟩
  rw [lo_cp,hi_cp]
  exact ll k (leP _ _)

theorem tests : Minima.Internal.TwoTests x y z ↔ Internal.TwoOpens x y z := by
  constructor
  · rintro ⟨V,W,⟨a,c,d⟩,⟨b,e,f⟩,g,h⟩
    exact ⟨a,b,V,W,c,d,e,f,g,h⟩
  rintro ⟨a,b,V,W,c,d,e,f,g,h⟩
  exact ⟨V,W,⟨a,c,d⟩,⟨b,e,f⟩,g,h⟩

theorem forward {F : Real M → M.obj} (d : OnCone (Internal.Above F)) :
    (OnCone (Internal.AboveJump F) → Internal.Cofinal (Internal.Shared F)) ∧
    (Internal.Cofinal (Internal.Shared F) → Internal.Cofinal (Internal.Nonbase F)) ∧
    (Internal.Cofinal (Internal.Nonbase F) → Internal.Cofinal (Internal.Tested F)) := by
  refine ⟨?_,?_,?_⟩
  · intro a b
    obtain ⟨u,h,v,e,r,g⟩ := Minima.Internal.i_to_ii (F:=F) a b
    exact ⟨u,h,v,r,e,g⟩
  · intro h b
    obtain ⟨u,hb,s⟩ := h b
    exact ⟨u,hb,Internal.shared_nonbase (fun _ _ _ => Minima.Internal.swap_random) s⟩
  intro h b
  obtain ⟨u,hb,n,a⟩ := Internal.cofinal_cone h d b
  obtain ⟨m,v⟩ := Minima.Internal.exists_randomMinimum u
  exact ⟨u,hb,Internal.nonbase_tested n a v.1 (leftCE v.leftCE) v.jump_le⟩

open FirstJump.RecoveryInternal FirstJump.CompactInternal FirstJump.ReadbackInternal
open RR.Internal.Reading
variable {J : Graph M} {G : Cuts M}

/-- The full §6 reduction. The attaining point is itself a random minimum
in the concrete internal Minima sense. The analytic inputs have to be
constructed in the same model. -/
theorem recover (ad : AD M) (dj : InModel J) (cj : Compact J)
    (dg : Defined G) (op : OpenCuts G) :
    ∃ B, ∀ x, TLe B x →
    (∀ r, ∃ z, Least (J x r) z ∧ MartinLof (join x r) z) →
    ∃ z, Minima.Internal.RandomMinimum x z ∧
      ∀ (F : Real M → M.obj) (y : Real M → Real M) (f E : Real M)
        (P : Real M → Real M → Prop) (a : N M) (Y : Real M) (l : N M)
        (t T : Real M → Real M) (D : Row M),
        RR.Internal.DegreeMap F → TLe x f →
        (∀ r, degree (y r) = degree (join x r)) →
        Small E → (∀ r, ¬AllOpen E r → F (join x r) = degree (join f r)) →
        PredicateInModel P → (∀ r, ∃ u, F (y r) = degree u ∧ P r u) →
        Rows (fun R u => Least (J x R) z ∧ P R u) a Y l t D → (∀ r v, Least (J x (join r v)) z → T r = t (join r v)) →
        MapD T → (∀ h, Thin (fun r => ¬HitInternal.ContinuousAt T r) h) →
        (∀ X k, ∃ tag, Covers G tag x z (Cyl X k) (Cyl Y l) D ∧ Separates G tag x z T) →
        (∃ p W, Computes (bit (join x f)) p ∧ Enumerates p W ∧ ∀ w, ¬OpenAt W 0 w ↔ w = z) ∧
        TLe z f ∧ TLe (jump x) f := by
  obtain ⟨B,g⟩ := readback ad dj cj (swap M) dg op
  refine ⟨B,fun x above sections => ?_⟩
  obtain ⟨z,L,u,v,r,rand,p⟩ := g x above sections
  have min := minimum u v r rand
  refine ⟨z,min,fun F y f E P a Y l t T D hF low eq small ae pred choice
    rows tr d ct cuts => ?_⟩
  obtain ⟨c,q⟩ := p F y f E P a Y l t T D hF low eq small ae pred choice rows tr d ct cuts
  exact ⟨c,q,min.jump_le.trans (join_le low q)⟩

end FirstJump.MinimumReceiver
