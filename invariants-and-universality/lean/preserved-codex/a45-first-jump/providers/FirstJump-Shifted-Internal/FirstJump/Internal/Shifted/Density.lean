import FirstJump.Internal.Shifted.Adjoin
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
variable {P Q : Real M → Prop} {n b d l : N M} {r s t u : Real M}


def two (M : Model.{u}) : N M := S 1
def five (M : Model.{u}) : N M := S (S (S (two M)))
def six (M : Model.{u}) : N M := S (five M)
def seven (M : Model.{u}) : N M := S (six M)
def hundred (M : Model.{u}) := plus (pow (six M)) (plus (pow (five M)) (pow (two M)))

theorem next_power (n : N M) : pow (S n) = plus (pow n) (pow n) := stretch_s 1 n

theorem hundred_bound (M : Model.{u}) : plus (hundred M) 1 ≤ pow (seven M) := by
  rw [hundred,add_assoc,add_assoc,seven,next_power]
  apply monoR
  rw [six,next_power]
  apply monoR
  have l (k : N M) : pow k ≤ pow (S k) := by rw [next_power];exact leP _ _
  apply ll _ (ll (l (S (two M))) (l (S (S (two M)))))
  rw [next_power]
  exact monoR _ (Sle.mpr (pow_pos _))

/-- The failure fraction is strictly below one hundredth. The witness
k is uniform over the finite approximations of the exceptional open. -/
def NearFull (P : Real M → Prop) (w : N M) :=
  ∃ U k, (∀ x, Agree (sample w) x (lo w) → ¬OpenAt U 0 x → P x) ∧
    ∀ n, lo w ≤ n →
      plus (stretch (times (hundred M) (amt (stage U 0 n) (sample w) (lo w) n)) k)
        (amt universeSet (sample w) (lo w) n) ≤
      stretch (amt universeSet (sample w) (lo w) n) k

theorem margin {a t : N M} (h : stretch a (seven M) ≤ t) :
    plus (stretch (times (hundred M) a) (seven M)) t ≤ stretch t (seven M) := by
  rw [←power_left,Grid.chain,times_comm (pow _),←Grid.chain,power_left]
  have q := left_mono (hundred M) h
  apply ll (monoL t q)
  have v : times (plus (hundred M) 1) t ≤ times (pow (seven M)) t := by
    rw [times_comm, times_comm (pow _)]
    exact left_mono _ (hundred_bound M)
  rw [add_times,times_comm 1,times_one,power_left] at v
  exact v

theorem portion {U : Real M} {a : Real M} {m : N M}
    (p : ¬Cut true U b a m) (l : m ≤ n) :
    stretch (amt (stage U 0 n) a m n) b ≤ amt universeSet a m n := by
  have v : ¬plus (stretch (amt (leftIn U n) a m n) b) (amt universeSet a m n) ≤
      stretch (amt universeSet a m n) b := fun t => p ⟨n,zle _,l,t⟩
  have f : amt universeSet a m n =
      plus (amt (leftIn U n) a m n) (amt (stage U 0 n) a m n) := by
    apply size_add (blockR (Reading.leftR _ _) _ _) (blockR (stageR _ _ _) _ _)
      (blockL (Reading.leftL _ _) _ l)
    · exact fun _ v h => v.2 h.2
    exact fun x => ⟨fun h => (em (stage U 0 n x)).symm.imp
      (fun e => ⟨h.1,e⟩) (fun e => ⟨h.1,e⟩),
      fun t => ⟨t.elim And.left And.left,trivial⟩⟩
  have g := le_of_lt ((total _ _).resolve_left v)
  rw [f,stretch_add] at g
  rw [f]
  exact drop_add g

theorem dense_cylinder (ad : AD M) (d : Region M P) (p : Positive P) :
    ∃ w, NearFull P w := by
  obtain ⟨k,t⟩ := p
  have v : ∃ U, (∀ x, ¬OpenAt U 0 x → P x) ∧ ¬Thin (fun x => ¬OpenAt U 0 x) (S k) := by
    apply Classical.byContradiction
    intro h
    exact t (from_closed ad d fun U u => not_not.mp fun y => h ⟨U,u,y⟩)
  obtain ⟨U,u,h⟩ := v
  have q : ¬∀ a m, Cut true U (seven M) a m := fun c => h (closed_gap c _)
  obtain ⟨a,r⟩ := Classical.not_forall.mp q
  obtain ⟨m,g⟩ := Classical.not_forall.mp r
  refine ⟨Cyl a m,U,seven M,fun x _ => u x,?_⟩
  intro n j
  have e := agreeCyl (sample_mem (Cyl a m))
  have z : lo (Cyl a m) = m := lo_tab _ _
  rw [z] at j ⊢
  have s (T : Real M → Prop) : amt T (sample (Cyl a m)) m n = amt T a m n := by
    apply congrArg (fun W => size W n)
    funext x
    exact propext ⟨fun h => ⟨fun i l => (e i l).trans (h.1 i l),h.2⟩,
      fun h => ⟨fun i l => (e i l).symm.trans (h.1 i l),h.2⟩⟩
  rw [s,s]
  exact margin (portion g j)

theorem choose_program (ad : AD M) {H : N M → Real M → Prop}
    (d : ChoiceDef M H) (u : AE (fun x => ∃ i, H i x)) : ∃ i w, NearFull (H i) w := by
  obtain ⟨b,t⟩ := positive_good (u (S 1))
  have v : ∃ i, ¬Thin (H i) (plus b (S i)) := by
    apply Classical.byContradiction
    intro k
    exact t (thin_sum ad d fun i => not_not.mp fun h => k ⟨i,h⟩)
  obtain ⟨i,p⟩ := v
  exact ⟨i,dense_cylinder ad (fun x => d (Num.const _) x) ⟨_,p⟩⟩

end FirstJump.Internal.Shifted
