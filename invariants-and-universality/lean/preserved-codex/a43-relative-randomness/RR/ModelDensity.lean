import RR.ModelInner
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

/-- Control on a whole cylinder, formulated using only finite counts. -/
def Cut (mode : Bool) (U : Real M) (b : N M) (a : Real M) (m : N M) :=
  At mode U universeSet b 0 a m

theorem raise_cut (h : Cut mode U b a m) (L : N M) :
    At mode U universeSet b L a m := by
  obtain ⟨n,l,q,r⟩ := h
  exact ⟨plus L n,leP _ _,ll q (leQ _ _),
    later (univR M) (univL 0) l q r (leQ _ _)⟩

theorem closed_at (L : N M) (h : Cut true U b a L) :
    At true U (leftIn U L) b L a L := by
  by_cases v : stage U 0 L a
  · exact empty_at _ _ _ _ (fun x r => stage_open _ (stageL _ _ _ _ _ r v))
  obtain ⟨n,u,q,t⟩ := raise_cut h L
  have r : amt (leftIn U L) a L n = amt universeSet a L n :=
    amt_eq fun x g => ⟨fun _ => trivial,fun _ l => v (stageL _ _ _ _ _
      (fun i y => (g i y).symm) l)⟩
  exact ⟨n,u,q,by rw [r];exact t⟩

theorem gap_bound (g : NearStage U 0 (plus b k) L) (l : L ≤ n)
    (u : Ratio true b (size (leftIn U n) n) (size (leftIn U L) n)) :
    stretch (size (leftIn U n) n) k ≤ pow n := by
  have h : size (leftIn U L) n =
      plus (size (leftIn U n) n) (size (Tail U 0 L n) n) := by
    apply size_add (leftR _ _) (tailR _ _ _ _) (leftL _ _)
    · exact fun _ a d => a d.1
    intro x
    constructor
    · intro a
      by_cases w : stage U 0 n x
      · exact .inr ⟨w,a⟩
      exact .inl w
    exact fun t => t.elim (fun w q => w (stage_mono l _ q)) And.right
  change plus (stretch (size (leftIn U n) n) b) (size (leftIn U L) n) ≤
    stretch (size (leftIn U L) n) b at u
  rw [h,stretch_add] at u
  have v := ll (leP _ _) (drop_add u)
  have e := near_tail g l
  rw [stretch_assoc] at e
  exact ll (stretch_mono _ v) e

/-- If every cylinder loses the same positive dyadic fraction, the
closed class has zero outer measure. -/
theorem closed_gap (h : ∀ a m, Cut true U b a m) (k : N M) :
    Thin (fun x => ¬OpenAt U 0 x) k := by
  obtain ⟨L,d⟩ := near_stage U 0 (plus b k)
  obtain ⟨n,l,q⟩ := no_stop (leftR U L) (leftL U L)
    (fun a => closed_at L (h a L))
  exact closed_thin (gap_bound d l q)

theorem closed_small {F : N M → Real M → Prop}
    (d : ChoiceDef M F) (l : ∀ i, Local i (F i))
    (h : ∀ m a, F m a → Cut false U b a m)
    (u : ∀ a, ¬OpenAt U 0 a → ∃ m, F m a) :
    Thin (fun x => ¬OpenAt U 0 x) b := by
  let Q := fun n x => stage U 0 n x ∨ ∃ m, m < n ∧ F m x
  have z : ChoiceDef M Q := by
    intro Γ A i x p t
    apply D.or (stageD (RV.const _) (Num.const _) p t)
    apply D.exN
    let j := Num.norm (V.last A)
    exact (j.lt p.up).and (d j t.up)
  have v (n) : Local n (Q n) := by
    rintro a x g (r|⟨m,q,k⟩)
    · exact .inl (stageL _ _ _ _ _ g r)
    exact .inr ⟨m,q,l m _ _ (g.mono (le_of_lt q)) k⟩
  have o (n j) (g : n ≤ j) (x) : Q n x → Q j x := by
    rintro (r|⟨m,q,k⟩)
    · exact .inl (stage_mono g _ r)
    exact .inr ⟨m,tll q g,k⟩
  obtain ⟨L,w⟩ := bounded_stage z v o (by
    intro a
    by_cases t : OpenAt U 0 a
    · obtain ⟨m,q⟩ := (covered _ _ _).mp t
      exact ⟨m,.inl q⟩
    obtain ⟨m,q⟩ := u a t
    exact ⟨S m,.inr ⟨m,next _,q⟩⟩)
  obtain ⟨n,_,y⟩ := stopping (univR M) (univL L) d l
    (fun m a t => raise_cut (h m a t) L) (by
      intro a c
      have r := (w a).resolve_right (fun ⟨i,j,t⟩ => c i j t)
      exact empty_at _ _ _ _ (fun x q => stage_open _ (stageL _ _ _ _ _ q r)))
  exact closed_thin (ll y (size_le (univR M) n))

end Reading
end RR.Internal
