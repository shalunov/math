import CohenCut.Random
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenCut
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
open CohenAssembly

/-- A 1-generic tape meets or locally avoids each relative effective open
row. A decidable code suffices (use stage padding for enumerated opens). -/
def OneGeneric (B G : Real M) :=
  ∀ U, TLe U B → ∀ i, regular (OpenAt U i) G

/-- Names for degrees, with an existential presentation for each cut. -/
def KCut (A y c : Real M) :=
  TLe A c ∧ TLe c y ∧ ¬TLe y c ∧ ∃ B G, degree B = degree c ∧
    degree (join B G) = degree y ∧ OneGeneric B G ∧ conull B G

def upper (y h : Real M) :=
  degree h = degree y ∨ ∃ r, AR y r ∧ degree h = degree (join y r)

theorem joins (a : TLe x A) (b : TLe y B) : TLe (join x y) (join A B) :=
  join_le (a.trans (join_l _ _)) (b.trans (join_r _ _))

theorem liftjoin (a : degree x = degree y) (b : degree A = degree B) :
    degree (join x A) = degree (join y B) :=
  (degree_eq _ _).mpr ⟨joins ((degree_eq _ _).mp a).1 ((degree_eq _ _).mp b).1,
    joins ((degree_eq _ _).mp a).2 ((degree_eq _ _).mp b).2⟩

theorem dj_equiv (a : degree x = degree y) :
    degree (jump (jump x)) = degree (jump (jump y)) :=
  (degree_eq _ _).mpr ⟨jump_mono (jump_mono ((degree_eq _ _).mp a).1),
    jump_mono (jump_mono ((degree_eq _ _).mp a).2)⟩

theorem double_jump_eq (h : TLe x (join V s)) (u : MartinLof (jump (jump V)) s) :
    degree (jump (jump (join V x))) = degree (join (jump (jump V)) x) :=
  (degree_eq _ _).mpr ⟨double_jump_bound h u,
    join_le (jump_mono (jump_mono (join_l _ _)))
      ((join_r _ _).trans ((le_jump _).trans (le_jump _)))⟩

theorem last_tape (d : degree (join B G) = degree y) (k : conull B G) (z : upper y x) :
    TLe y x ∧ ∃ r, recovers B G r ∧ TLe x (join (join B G) r) := by
  rcases z with l|⟨r,z,l⟩
  · obtain ⟨E,u,v⟩ := k
    obtain ⟨r,g⟩ := native_random_exists E
    exact ⟨((degree_eq _ _).mp l).2,r,v r (small_avoid u (TLe.refl _) g),
      ((degree_eq _ _).mp (l.trans d.symm)).1.trans (join_l _ _)⟩
  exact ⟨(join_l _ _).trans ((degree_eq _ _).mp l).2,r,ar_recovers k d z,
    ((degree_eq _ _).mp l).1.trans (joins ((degree_eq _ _).mp d).2 (TLe.refl _))⟩

theorem recovered_input (a : KCut A y K) (z : upper y x) (p : degree x = degree (join V s))
    (u : MartinLof (jump (jump V)) s) :
    TLe y (join V s) ∧ TLe y (join (jump (jump V)) K) := by
  obtain ⟨_,_,_,B,G,b,d,_,k⟩ := a
  obtain ⟨v,r,f,h⟩ := last_tape d k z
  obtain ⟨w,t⟩ := (degree_eq _ _).mp p
  obtain ⟨q,l⟩ := (degree_eq _ _).mp d
  have h₀ := t.trans h
  have h₁ := v.trans w
  have g := f V s ((join_l _ _).trans h₀) ((join_r _ _).trans h₀) u (q.trans h₁)
  exact ⟨h₁,(l.trans (join_le (join_r _ _) g)).trans
    (joins (TLe.refl _) ((degree_eq _ _).mp b).1)⟩

/-- The fixed-cut assertion of 8.11.5. A,y,K,x,V are arbitrary names of
a,y,c,h,v respectively. The random tape in the last equality is the
original s. No join equality is required for the last implication. -/
theorem replacement {A y K : Real M} (a : KCut A y K) (x : Real M) (z : upper y x)
    (V s : Real M) (p : degree x = degree (join V s)) (u : MartinLof (jump (jump V)) s) :
    degree (jump (jump (join V K))) = degree (join (jump (jump V)) K) ∧
    degree (join (jump (jump V)) K) = degree (join (jump (jump V)) y) ∧
    degree (join (jump (jump V)) y) = degree (jump (jump (join V y))) ∧
    (degree (join V y) = degree x →
      degree (join (jump (jump V)) K) = degree (jump (jump x)) ∧
      degree (join (jump (jump V)) K) = degree (join (jump (jump V)) s) ∧
      MartinLof (jump (jump V)) s) ∧
    (¬TLe y V → ¬TLe K (jump (jump V))) := by
  obtain ⟨q,g⟩ := recovered_input a z p u
  have k := a.2.1
  have eq := (degree_eq _ _).mpr
    ⟨joins (TLe.refl (jump (jump V))) k,join_le (join_l _ _) g⟩
  have j := (double_jump_eq q u).symm
  refine ⟨double_jump_eq (k.trans q) u,eq,j,fun h => ?_,fun n d => ?_⟩
  · have e := eq.trans (j.trans (dj_equiv h))
    exact ⟨e,e.trans ((dj_equiv p).trans (double_jump_eq (join_r _ _) u)),u⟩
  exact n (intersection q (g.trans (join_le (TLe.refl _) d)) u)

end CohenCut
