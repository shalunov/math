import Edge.Common
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted LeastPredecessor.Internal
noncomputable section
namespace Edge
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {F H : Real M → Prop}
open Classical Computes
open FirstJump.Minima.Internal IU8114.Finite
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

variable {D : N M → N M → Real M → Prop} {J : Real M → M.obj}

theorem digits_check {Z : N M → Real M} (d : Stages X D)
    (b : Digits X Z) (i : Computes (bit X) a) (t : Computes (bit X) c) :
    Check (bit X) (fun n => D (a n) (c n) (Z n)) := by
  apply (d.check i t (b.tab t)).congr
  intro n
  have v := sample_agrees (Z n) (c n)
  exact ⟨d.localAt _ _ _ _ (flip v),d.localAt _ _ _ _ v⟩

def sliceAt (D : N M → N M → Real M → Prop) (Y : Real M) (i t : N M) (V : Real M) :=
  D i t (join Y V)

theorem slice_stages (d : Stages X D) (Y : Real M) : Stages (join X Y) (sliceAt D Y) :=
  ⟨fun _ _ _ _ v => d.localAt _ _ _ _ (LeastPredecessor.Internal.weave (same _ _) v),
    fun _ _ _ l _ => d.grow _ _ _ l _,
    digits_check (D:=D) (raiseStages (join_l _ _) d)
      ((Digits.fixed (join_r _ _)).weave (Digits.word ident.right.right)) ident.left ident.right.left⟩

theorem stagesRegion (d : Stages X D) (i t : N M) : Region M (D i t) :=
  checked_region (d.localAt _ _) (d.check (kon _) (kon _) ident)

def exceeds (D : N M → N M → Real M → Prop) (k n t : N M) (Y : Real M) :=
  pow t < stretch (size (sliceAt D Y n t) t) k

theorem exceeds_stages (d : Stages X D) (k : N M) : Stages X (exceeds D k) := by
  constructor
  · intro n t Y Z h a
    exact tll a (stretch_mono _ (size_mono (stagesRegion (slice_stages d Y) _ _)
      (stagesRegion (slice_stages d Z) _ _) t
        fun _ => d.localAt _ _ _ _ (LeastPredecessor.Internal.weave h (same _ _))))
  · intro n t s h Y a
    obtain ⟨j,rfl⟩ := apart h
    have b := slice_stages d Y
    have r := stretch_lt j a
    unfold pow at r
    rw [←stretch_assoc,stretch_swap,←size_scale (stagesRegion b _ _) (b.localAt _ _)] at r
    exact tll r (stretch_mono _ (size_mono (stagesRegion b _ _) (stagesRegion b _ _)
      _ (b.grow _ _ _ (leP _ _))))
  have c : Computes (bit X) (fun i => size
      (sliceAt D (sample (hi (hi i))) (lo i) (lo (hi i))) (lo (hi i))) := by
    apply sizePC (P:=fun i => sliceAt D (sample (hi (hi i))) (lo i) (lo (hi i)))
      ident.right.left (fun _ => (slice_stages d _).localAt _ _)
    exact digits_check d ((Digits.word ident.left.right.right).weave (Digits.word ident.right))
      ident.left.left ident.left.right.left
  exact Check.lt (shiftPC (kon 1) ident.right.left) (shiftPC c (kon k))

theorem exceeds_null (ad : AD M) (d : Stages X D) (g : ∀ k, Thin (lim D) k) (k l : N M) :
    Thin (lim (exceeds (front D) k)) l := by
  have z : AE (fun V => ¬ lim D V) := fun i => (g i).sub fun _ t => not_not.mp t
  have w := fubini_out false ad (P:=fun V => ¬lim D V) (fun v => (limR d v).neg) z
  apply (w l).sub
  intro Y v h
  have q : ∀ i, Thin (lim (sliceAt D Y)) i := fun i => (h i).sub fun _ t u => u t
  have a := slice_stages d Y
  obtain ⟨n,p⟩ := front_cheap ad a q k
  obtain ⟨t,r⟩ := v n
  have b := front_stages a
  exact nlt (clopen_price (stagesRegion b n t) (b.localAt _ _)
    (p.sub fun _ u => ⟨t,u⟩)) r

/-- Effective Fubini at a specified weakly 2-random input. -/
theorem weak_section (ad : AD M) (r : Weak X R) (d : Stages X D)
    (g : ∀ k, Thin (lim D) k) (k : N M) :
    Thin (fun V => lim D (join R V)) k := by
  have p := r _ (exceeds_stages (front_stages d) k) (exceeds_null ad d g k)
  obtain ⟨n,h⟩ := Classical.not_forall.mp p
  have a := front_stages (slice_stages d R)
  obtain ⟨U,_,_,eq⟩ := a.realize
  have b : ∀ t, stretch (size (stage U n t) t) k ≤ pow t := by
    intro t
    rw [show stage U n t = front (sliceAt D R) n t from funext fun V => propext (eq _ _ _)]
    exact (total _ _).resolve_right fun v => h ⟨t,v⟩
  have c : Stages (join X R) (fun _ => front (sliceAt D R) n) :=
    ⟨fun _ => a.localAt _,fun _ => a.grow _,a.check (kon n) ident.right.left ident.right.right⟩
  obtain ⟨W,_,_,q⟩ := c.realize
  refine ⟨W,(bound_iff _ _).mpr ?_,?_⟩
  · intro t
    change stretch (size (stage W k t) t) k ≤ pow t
    rw [show stage W k t = stage U n t from funext fun V => propext ((q k t V).trans (eq n t V).symm)]
    exact b t
  intro V v
  obtain ⟨t,s⟩ := (front_iff d).mp v n
  exact stage_open _ ((q k t V).mpr s)

/-- The two remaining inputs are the chart and the shared coin. -/
theorem actual_sections (ad : AD M) (h : Directed.High J P C) (l : TLe C B)
    (r : Directed.Root J P B R) (d : Stages B D) (g : ∀ k, Thin (lim D) k) :
    AE (fun Z => AE (fun E => ¬lim D (join R (join Z E)))) := by
  have a := weak_section ad (actual_weak ad h l r) d g
  exact fubini_out false ad (P:=fun V => ¬lim D (join R V))
    (fun v => (limR d ((RV.const _).join v)).neg) (fun i => (a i).sub fun _ b => not_not.mp b)
end Edge
