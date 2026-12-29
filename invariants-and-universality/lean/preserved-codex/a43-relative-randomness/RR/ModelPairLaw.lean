import RR.ModelCommonSeed
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

variable {X Y : N M → Real M → Real M} {w t l : N M}
variable {L K : N M → N M → Real M} {b : N M}

def sampled (c : Coins w) (L : N M → N M → Real M) (i : N M) (y : Real M) :=
  L i (Grid.digit c y)

theorem sampledD (c : Coins w) (h : LawsD L) : FamilyD M (sampled c L) :=
  fun i y => h i (Grid.digitD c y)

theorem sampled_eq (c : Coins w) (L : N M → N M → Real M) (i : N M)
    (a : Agree x y c.width) : sampled c L i x = sampled c L i y := by
  unfold sampled Grid.digit
  rw [cyl_eq a]

theorem sampled_count (c : Coins w) (h : LawsD L) {Z : Real M → Prop}
    (v : Region M Z) (i : N M) :
    size (fun y => Z (sampled c L i y)) c.width = mass w (L i) Z := by
  apply Card.value
  apply (tally_card (P:=fun j => Z (L i j)) (fun j => v (h (Num.const _) j)) w).map
    (look_in c.list)
  · exact fun j k a b => c.full.1 j k a.2 b.2
  intro z
  constructor
  · rintro ⟨y,rfl,a⟩
    exact ⟨_,⟨a,(Grid.digit_get c y).1⟩,(Grid.digit_get c y).2⟩
  rintro ⟨j,⟨a,u⟩,rfl⟩
  have e := (level_iff _ _).mp (c.full.has u)
  refine ⟨sample (look c.list j),e,?_⟩
  change Z (L i (Grid.digit c (sample (look c.list j))))
  rwa [(Grid.digit_iff c u _).mpr e.symm]

theorem finite_local (c : Coins m) (p : Coins w) (L : N M → N M → Real M)
    (d : LawsD L) (h : Grid.blockDepth c p n ≤ l) (t : N M)
    (a : Agree x y l) : finiteStream c p L n t x = finiteStream c p L n t y := by
  obtain ⟨g⟩ := has_grid n w
  obtain ⟨s,j,u,v,q⟩ := g.read_exists c p x
  have z : FamilyD M (fun _ x => x) := fun _ x => x
  exact (g.tape_eq c p z d q t).trans (g.tape_eq c p z d
    (g.read_local c p u v h x y a q) t).symm

def Paired (c : Coins m) (X Y : N M → Real M → Real M) (n t k b : N M)
    (p : Coins w) (L K : N M → N M → Real M) :=
  LawsD L ∧ LawsD K ∧
  (∃ U : Real M, Thin (OpenAt U 0) (plus b n) ∧
    ∀ y, ¬ OpenAt U 0 y → Matches p n k X L y ∧ Matches p n k Y K y) ∧
  ∃ E : Real M, Bound E b ∧ ∀ y, ¬OpenAt E b y →
    Agree (stream c X n t y) (finiteStream c p L n t y) k ∧
    Agree (stream c Y n t y) (finiteStream c p K n t y) k

theorem paired (ad : AD M) (c : Coins m) (u : FamilyD M X) (v : FamilyD M Y)
    (n t k b : N M) :
    ∃ (d : N M) (p : Coins (pow d)) (L K : N M → N M → Real M),
      p.width = d ∧ Paired c X Y n t k b p L K := by
  obtain ⟨U,d,p,L,K,g,a,z,w,e⟩ := common_seed ad u v n k (plus b n)
  obtain ⟨E,q,o⟩ := lanes_price ad n (openR _ _) w
  refine ⟨d,p,L,K,g,a,z,⟨U,w,e⟩,E,q,?_⟩
  intro y l
  have f (i) (h : i < n) := e (lane (S i) y) (fun r => l (o _ ⟨i,h,r⟩))
  exact ⟨stream_matches c p u a (fun i h => (f i h).1) _,
    stream_matches c p v z (fun i h => (f i h).2) _⟩

theorem pair_count (c : Coins m) (p : Coins w)
    (h : Paired c X Y n t k b p L K)
    {Z : Real M → Prop} (v : Region M Z) (z : Inc Z) (u : Inside a)
    (q : ∀ i, i < n → Diff w (a i) (L i) (K i)) (l' : Grid.blockDepth c p n ≤ l) :
    times w (size (fun y => Z (finiteStream c p L n t y)) l) ≤
      plus (times w (size (fun y => Z (finiteStream c p K n t y)) l))
        (times (times (volume w n) (sigma n a)) (Grid.multiplicity c p n l)) :=
  Grid.tape_discrepancy c p (F:=fun _ x => x) (fun _ r => r)
    (fun _ _ _ e => e) v z h.1 h.2.1 u q _ l'

end Shift
end Lottery
end Listing
end RR.Internal
