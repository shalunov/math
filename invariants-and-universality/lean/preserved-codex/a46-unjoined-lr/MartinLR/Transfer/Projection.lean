import FirstJump.Transfer.Internal
import FirstJump.SingletonInternal

/-! Compact projections at the actual oracle. The projected tree only tests
whether some sample still survives its current level. Passing to a single
infinite witness uses the model compactness theorem. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


def PathClass (x : Real M) (E : Real M → Prop) :=
  ∃ T, TLe T x ∧ TreeOf E T

namespace PathClass
variable {x y a b T : Real M} {E F : Real M → Prop} {n : N M}

theorem iff_closed : PathClass x E ↔ EffectivelyClosed x E := by
  constructor
  · rintro ⟨T,t,h⟩
    refine ⟨Exit.treeOpen T,Exit.treeOpenPC t,fun r => ?_⟩
    rw [Exit.outside,h]
    exact ⟨fun u ⟨n,v⟩ => nz ((u n).symm.trans v),
      fun u n => (bit_cases _ _).resolve_left (fun v => u ⟨n,v⟩)⟩
  rintro ⟨U,t,e⟩
  obtain ⟨T,l,q⟩ := FirstJump.RecoveryInternal.enum_tree (emitAllPC t) (registers U)
  exact ⟨T,l,fun r => (e r).trans (q r)⟩

theorem weaken (d : PathClass x E) (u : TLe x y) : PathClass y E := by
  obtain ⟨T,t,h⟩ := d
  exact ⟨T,t.trans u,h⟩

theorem region (d : PathClass x E) : Region M E := by
  obtain ⟨U,_,h⟩ := iff_closed.mp d
  exact fun v => (openR _ _ v).neg.congr fun _ => (h _).symm

theorem closed (d : PathClass x E) : Closed E := by
  obtain ⟨T,_,h⟩ := d
  intro z g
  apply (h z).mpr
  intro n
  obtain ⟨a,v,u⟩ := g n
  rw [cyl_eq u]; exact (h a).mp v n

theorem positive (d : PathClass x E) (e : E a) (r : MartinLof x a) : Positive E := by
  obtain ⟨T,t,h⟩ := d
  obtain ⟨i,j,q,v⟩ := positive_of_random t ((h _).mp e) r
  exact FirstJump.AttainmentInternal.positive h q v

theorem inter (d : PathClass x E) (g : PathClass x F) :
    PathClass x (fun a => E a ∧ F a) := by
  obtain ⟨T,t,h⟩ := d
  obtain ⟨U,u,v⟩ := g
  obtain ⟨W,w,j⟩ := check_real ((Check.eq t (kon 1)).both (Check.eq u (kon 1)))
  refine ⟨W,w,fun r => ?_⟩
  dsimp only
  simp only [h r,v r,bit_one (a:=W),j]
  exact ⟨fun ⟨p,q⟩ i => ⟨p i,q i⟩,fun l => ⟨fun i => (l i).1,fun i => (l i).2⟩⟩

/-- Only prefix access and an internal computable modulus are used. -/
def Map (x : Real M) (f : Real M → Real M) :=
  Accessible (bit x) (fun i => f (sample i)) ∧
    ∃ g : Fn M, Computes (bit x) g ∧ ∀ n a b, Agree a b (g n) → Agree (f a) (f b) n

variable {f g : Real M → Real M}
theorem Map.input (x : Real M) : Map x (fun a => a) :=
  ⟨sampleAccess ident,_,ident,fun _ _ _ => id⟩
theorem Map.fixed (h : TLe a x) : Map x (fun _ => a) :=
  ⟨Computes.ap h ident.right,_,kon 0,fun _ _ _ _ _ _ => rfl⟩
theorem Map.left (u : Map x f) : Map x (fun a => evenPart (f a)) := by
  obtain ⟨d,l,k,h⟩ := u
  exact ⟨d.even,_,k.ap (ident.add ident),fun n a b t => (split_agree (h (ev n) a b t)).1⟩
theorem Map.right (u : Map x f) : Map x (fun a => oddPart (f a)) := by
  obtain ⟨d,l,k,h⟩ := u
  exact ⟨d.odd,_,k.ap (ident.add ident),fun n a b t => (split_agree (h (ev n) a b t)).2⟩
theorem Map.pair (u : Map x f) (v : Map x g) : Map x (fun a => join (f a) (g a)) := by
  obtain ⟨d,l,k,h⟩ := u
  obtain ⟨e,w,t,r⟩ := v
  exact ⟨d.weave e,_,k.add t,fun n a b z =>
    (inter_agree (h n a b (z.mono (leP _ _))) (r n a b (z.mono (leQ _ _)))).mono (leP _ _)⟩

theorem pre (d : PathClass x E) (u : Map x f) : PathClass x (fun a => E (f a)) := by
  obtain ⟨T,t,h⟩ := d
  obtain ⟨v,g,c,m⟩ := u
  let Q := fun w n => g n ≤ lo w → bit T (Cyl (f (sample w)) n) = 1
  have a : Check (bit x) (fun i => Q (lo i) (hi i)) := by
    have b := (Check.le (c.ap ident.right) ident.left.left).both
      (Check.eq (Computes.ap t ((v.pre ident.left).cylinder ident.right)) (kon 1)).neg
    exact b.neg.congr fun _ => ⟨fun j l => not_not.mp (fun p => j ⟨l,p⟩),fun j l => l.2 (j l.1)⟩
  obtain ⟨U,b,k⟩ := check_real (checkEvery (T:=Q) a ident.left.succ)
  refine ⟨U,b,fun r => ?_⟩
  dsimp only; rw [h]
  have law (n : N M) : bit U (Cyl r n) = 1 ↔ ∀ i, i < S n → g i ≤ n →
      bit T (Cyl (f (sample (Cyl r n))) i) = 1 := by
    rw [bit_one,k]
    simp only [Q,show lo (Cyl r n) = n from lo_tab _ _]
  have e (n i : N M) (l : g i ≤ n) :
      Cyl (f r) i = Cyl (f (sample (Cyl r n))) i :=
    cyl_eq (m _ _ _ ((agreeCyl (sample_mem _)).mono l))
  constructor
  · intro z n
    exact (law n).mpr fun i _ l => by rw [← e n i l]; exact z i
  intro z i
  rw [e (plus i (g i)) i (leQ _ _)]
  exact (law _).mp (z _) i (ltS.mpr (leP _ _)) (leQ _ _)

theorem proj (d : PathClass x E) : PathClass x (fun a => ∃ b, E (join a b)) := by
  obtain ⟨T,t,h⟩ := d
  let Q := fun w j => ¬Lives T (lo w) (join (sample w) (sample j))
  have check : Check (bit x) (fun i => Q (lo i) (hi i)) := by
    let v := (sampleAccess (ident.left (o:=bit x))).weave (sampleAccess ident.right)
    apply (livesPC t ident.left.left (v.cylinder ident.left.left)).neg.congr
    intro i
    apply not_congr
    have u := agreeCyl (sample_mem (Cyl (join (sample (lo i)) (sample (hi i))) (lo (lo i))))
    exact ⟨livesL _ _ _ _ (fun j l => (u _ l).symm), livesL _ _ _ _ u⟩
  obtain ⟨U,u,g⟩ := check_real (checkEvery (T:=Q) check (lastWordPC ident.left).succ).neg
  refine ⟨U,u,fun r => ?_⟩
  have law (n : N M) : bit U (Cyl r n) = 1 ↔ ∃ s, Lives T n (join r s) := by
    rw [bit_one,g]
    simp only [Q,show lo (Cyl r n) = n from lo_tab _ _]
    have v := agreeCyl (sample_mem (Cyl r n))
    constructor
    · intro p
      obtain ⟨j,b⟩ := not_forall.mp p
      exact ⟨sample j,livesL _ _ _ _
        (fun k e => ((inter_agree v (z:=sample j) (r:=sample j) (fun _ _ => rfl)).mono
          (leP _ _) k e).symm) (not_not.mp (not_imp.mp b).2)⟩
    rintro ⟨s,b⟩ p
    exact p (Cyl s n) (ltS.mpr (level_le _ _ ⟨s,rfl⟩))
      (livesL _ _ _ _ ((inter_agree v (agreeCyl (sample_mem _))).mono (leP _ _)) b)
  constructor
  · rintro ⟨s,b⟩ n
    exact (law _).mpr ⟨s,(lives_iff _ _ _).mpr fun k _ q =>
      nz ((((h _).mp b) k).symm.trans q)⟩
  intro b
  apply Classical.byContradiction
  intro a
  let P := fun n s => stage (Exit.treeOpen T) 0 n (join r s)
  have defn : ChoiceDef M P := fun i s => stageD (RV.const _) (Num.const _) i ((RV.const r).join s)
  have loc (n) : Local n (P n) :=
    fun s v z => stageL _ _ _ _ _ ((inter_agree (x:=r) (y:=r) (fun _ _ => rfl) z).mono (leP _ _))
  have all (s) : ∃ n, P n s := by
    apply (covered _ _ _).mp
    apply (Exit.outside _ _).mpr
    apply Classical.byContradiction; intro f
    exact a ⟨s,(h _).mpr fun i => (bit_cases _ _).resolve_left (fun q => f ⟨_,q⟩)⟩
  obtain ⟨n,j⟩ := bounded_stage defn loc (fun _ _ l _ => stage_mono l _) all
  obtain ⟨s,q⟩ := (law _).mp (b n)
  exact q (j s)

end PathClass
end MartinLR.Transfer

