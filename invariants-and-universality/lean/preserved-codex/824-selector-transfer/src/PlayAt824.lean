import Legal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {W E s V x S p r : M.obj} {side : Bool}

theorem fixed_prefix (a : ∀ i, Holds M V (pair h (zero h) i) ↔ onBit M x i) (n v : O M) :
    requiresAt (fixBit h W true) (fixBit h W false) (Holds M V) (pair h n v) ↔
      Run.pattern M W (M.succ n.val) v.val x := by
  rw [pattern_iff h]
  constructor
  · intro g i z
    constructor
    · exact fun y => (a i).mp (g.1 _ ⟨i,rfl,(bit_pair h ..).mpr ⟨z,iff_of_true y rfl⟩⟩)
    · intro b
      exact Classical.byContradiction fun y => g.2 _
        ⟨i,rfl,(bit_pair h ..).mpr ⟨z,iff_of_false y Bool.false_ne_true⟩⟩ ((a i).mpr b)
  · intro g
    constructor
    · rintro _ ⟨i,rfl,y⟩
      obtain ⟨z,t⟩ := (bit_pair h ..).mp y
      exact (a _).mpr ((g _ z).mp (t.mpr rfl))
    · rintro _ ⟨i,rfl,y⟩ b
      obtain ⟨z,t⟩ := (bit_pair h ..).mp y
      exact Bool.false_ne_true (t.mp ((g _ z).mpr ((a _).mp b)))

theorem playing (w : works M W) (rx : real M x)
    (a : ∀ i, Holds M V (pair h (zero h) i) ↔ onBit M x i) :
    Layer.cover (legal h W E s side) (fixBit h W true) (fixBit h W false) (Holds M V) ↔
      follows h W E s x side := by
  constructor
  · intro c n own k d
    obtain ⟨_,⟨⟨v,rfl⟩,b⟩,l⟩ := c n
    have p := (fixed_prefix h a n v).mp l
    have m : Run.pattern M W n.val v.val x := fun i u => p i ((h.succ_iff ..).mpr (.inr u))
    refine Iff.trans (sign_rule ?_) ((pattern_iff h n v).mp p n (.inr rfl))
    exact fun c z => b _ c ((ans_pair h ..).mpr ⟨own,z,k,(lead_iff m).mpr d,rfl⟩)
  · intro g n
    obtain ⟨l,t,p⟩ := prefix_exists h w rx (h.succ_nat n.property)
    let v : O M := ⟨l,t⟩
    have m : Run.pattern M W n.val v.val x := fun i u => p i ((h.succ_iff ..).mpr (.inr u))
    refine ⟨_,⟨⟨v,rfl⟩,?_⟩,(fixed_prefix h a n v).mpr p⟩
    intro i c e
    obtain ⟨own,u,k,b,rfl⟩ := (ans_pair h ..).mp e
    exact (g n own k ((lead_iff m).mp b)).trans
      ((((pattern_iff h n v).mp p n (.inr rfl))).symm.trans u)

def loss (M : Sets.{u}) (E p r S : M.obj) (side : Bool) :=
  ∃ x, real M x ∧ obeys M E S x side ∧ (I M p x r ↔ (!side) = true)

theorem win_iff : wins M E p r S side ↔ ¬ loss M E p r S side := by
  constructor
  · rintro g ⟨x,rx,a,b⟩
    have e := (g _ rx a).symm.trans b
    cases side <;> simp at e
  · intro g x rx a
    apply Classical.byContradiction
    intro c
    apply g
    refine ⟨x,rx,a,?_⟩
    cases side <;> simp at c ⊢ <;> exact c

theorem fixed_search {D : System M} (cp : code M p) (rr : real M r)
    (u : Bad.realizes h D p r false (!side)) (w : works M W)
    (m : strategy M S) (g : describes h W s S) :
    (∃ V, sat D V ∧ Layer.cover (legal h W E s side) (fixBit h W true) (fixBit h W false)
      (Holds M V)) ↔ loss M E p r S side := by
  constructor
  · rintro ⟨V,t,e⟩
    obtain ⟨x,rx,a⟩ := Bad.first h V
    have y : Circuit.correct M p x r V := Bad.read h u t a
    exact ⟨x,rx,(ordinary_play h w m g rx).mp ((playing h w rx a).mp e),
      (emitted h cp rx rr y (zero h)).trans (Bad.prescription h u t _ _ (.inl ⟨rfl,rfl⟩))⟩
  · rintro ⟨x,rx,a,e⟩
    obtain ⟨V,t,b⟩ := Bad.specific_solution h u cp rr rx e
    exact ⟨_,t,(playing h w rx b).mpr ((ordinary_play h w m g rx).mpr a)⟩
end Brief824.Game
