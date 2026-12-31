import MartinLR.SteadyInterface
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Time
open Classical Computes Hyp
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2 (list)
open FirstJump.Internal.Shifted (tables AE)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open MartinLR.Distribution MartinLR.Rates
open MartinLR.Recovery.Hidden
open FirstJump.Coding.Internal
open Rounding (distance distance_symm to_distance)
open RR.Internal.Listing.Lottery.Grid (digit digit_get digitD draw_design)
universe u
variable {M : Model.{u}} {x y z r s t m P E : Real M}
variable {a b c d e i j n q g w k l p h L B d' k' : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K I₁ I₂ I₃ I₄ I₅ : Γ → N M}
variable {f u₀ t₀ : Fn M} {K₀ : Real M} {v₀ : Full K₀}
variable {F : Real M → M.obj} {β Δ u : Real M → Real M}
variable {G V : Real M → N M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5800

def avg (k : N M) := Energy.mass (list k)
def atm (k i : N M) := point (list k) i
def idx (k : N M) (x : Real M) := Grid.digit (list k) x
def fuse (k i j : N M) := join (atm k i) (atm k j)

theorem idx_eq (k : N M) {x y : Real M} (a : Agree x y k) : idx k x = idx k y :=
  (draw_design (digit_get (list k) y).1 x).mpr fun i t =>
    ((point_eq (list k) y) i t).trans (a i t).symm

theorem fuse_inj {i' j' : N M} (a : i < pow k) (b : j < pow k)
    (c : i' < pow k) (v : j' < pow k)
    (h : idx (ev k) (fuse k i j) = idx (ev k) (fuse k i' j')) : i = i' ∧ j = j' := by
  have z : Agree (fuse k i j) (fuse k i' j') (ev k) := by
    intro l t
    have m := point_eq (list (ev k)) (fuse k i j) l t
    change bit (atm _ (idx (ev k) (fuse k i j))) l = _ at m
    rw [h] at m
    exact m.symm.trans (point_eq (list (ev k)) _ l t)
  have p := pair_agree z (refl _)
  have q := seed_agree z (refl _)
  unfold fuse at p q
  rw [pair_join,pair_join] at p
  rw [seed_join,seed_join] at q
  exact ⟨(point_id (list k) a).symm.trans ((idx_eq k p).trans (point_id (list k) c)),
    (point_id (list k) b).symm.trans ((idx_eq k q).trans (point_id (list k) v))⟩

def foldTicket (k w : N M) :=
  cp (idx (ev k) (fuse k (lo w) (lo (hi w)))) (hi (hi w))

theorem fold_eq (k i j u : N M) :
    foldTicket k (cp i (cp j u)) = cp (idx (ev k) (fuse k i j)) u := by
  rw [foldTicket,lo_cp,hi_cp,lo_cp,hi_cp]

theorem fold_in (k : N M) : Inside (foldTicket k) :=
  let w := Num.norm (V.root M)
  graph_exists ((Grid.digitD (list (ev k)) ((pointD (list k) w.lo).join
    (pointD (list k) w.hi.lo))).cp w.hi.hi)

theorem weave (a : Measured G) (b : Window (ev k) G) :
    avg (ev k) G = avg k (fun x => avg k (fun y => G (join x y))) := by
  let c := list k
  let T := fun i => Energy.tickets c (fun y => G (join (atm k i) y))
  have t : SeqDef M T := by
    intro Γ A I J i z
    apply D.exN
    apply D.exN
    let j := (Num.norm (V.last A)).up
    let y := Num.norm (V.last A.up)
    exact (j.lt (Num.const _)).and ((y.lt (a ((pointD c i.up.up).join (pointD c j)))).and
      (z.up.up.eq (j.cp y)))
  have h : Measured (fun x => avg k (fun y => G (join x y))) :=
    @fun _ A X x => Energy.massD c (f:=fun z y => G (join (X z) y)) (a (x.up.join (pointD c (Num.norm (V.last _)))))
  apply Card.eq (Energy.ticket_card (list (ev k)) a)
  apply Card.map (pile_card (n:=pow k) (f:=fun i => avg k (fun y => G (join (atm k i) y))) t (measured_in (F:=fun x => avg k (fun y => G (join x y))) c h) (fun i _ => Energy.ticket_card c
    (F:=fun y => G (join (atm k i) y))
    (fun y => a ((RV.const (atm k i)).join y)))) (fold_in k)
  · rintro _ _ ⟨i,_,hi,⟨j,v,hj,_,rfl⟩,rfl⟩ ⟨i',_,hi',⟨j',v',hj',_,rfl⟩,rfl⟩ e
    rw [fold_eq,fold_eq] at e
    obtain ⟨z,rfl⟩ := cp_inj e
    obtain ⟨rfl,rfl⟩ := fuse_inj hi hj hi' hj' z
    rfl
  intro z
  constructor
  · rintro ⟨i,v,hi,hv,rfl⟩
    let x := atm (ev k) i
    let j := idx k (pairPart x)
    let l := idx k (seedPart x)
    have r : Agree (fuse k j l) x (ev k) := by
      have y := join_local (point_eq c (pairPart x)) (point_eq c (seedPart x))
      rw [split_join] at y
      exact y
    refine ⟨cp j (cp l v),⟨j,_,(digit_get _ _).1,⟨l,v,(digit_get _ _).1,?_,rfl⟩,rfl⟩,?_⟩
    · change v < G (fuse k j l)
      rw [b _ _ r]
      exact hv
    rw [fold_eq,idx_eq _ r]
    exact congrArg (fun u => cp u v) (point_id _ hi)
  rintro ⟨_,⟨i,_,hi,⟨j,z,hj,hz,rfl⟩,rfl⟩,rfl⟩
  rw [fold_eq]
  refine ⟨_,z,(digit_get _ _).1,?_,rfl⟩
  dsimp only
  rw [b _ _ (point_eq (list (ev k)) (fuse k i j))]
  exact hz

end MartinLR.Time
