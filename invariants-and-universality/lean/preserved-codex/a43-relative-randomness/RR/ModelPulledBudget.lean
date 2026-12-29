import RR.ModelForcedCost

/-! The budget persists at exceptional inputs. Excess would already be
witnessed by a model-finite list of hits, and these simultaneous positive
facts persist on a cylinder meeting the conull domain. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Consumer
universe u
variable {M : Model.{u}}
open Classical Computes Listing
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
variable {B X Y R r s D E H : Real M} {g a : Real M → Real M} {p q : Op M} {j k : N M}

theorem meet_good (d : Small D) (r : Real M) (n : N M) :
    ∃ s, Agree r s n ∧ ¬AllOpen D s := by
  apply Classical.byContradiction
  intro bad
  have g (s) (h : Agree r s n) : AllOpen D s := not_not.mp (fun z => bad ⟨s,h,z⟩)
  obtain ⟨U,b⟩ := mark_set (fun _ w => w = Cyl r n)
    ((Num.norm (V.root M)).hi.eq (Num.const _))
  obtain ⟨T,t⟩ := mark_set (fun _ w => Mark D (S n) w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  have u : Cap T (S n) 1 := by
    intro i
    have z : Hit T 0 i = Hit D (S n) i := by
      funext w
      simp only [Hit,t]
    rw [charge,z]
    exact (small_iff D).mp d _ _
  have m : ∀ x, OpenAt U 0 x → OpenAt T 0 x := by
    rintro y ⟨w,v,c⟩
    rw [(b _ _).mp v] at c
    obtain ⟨z,l,f⟩ := g y (agreeCyl c) (S n)
    exact ⟨z,(t _ _).mpr l,f⟩
  have v : 1 ≤ charge U 0 n := by
    apply (Card.one (P:=fun z => z = Cyl r n) (fun _ => Iff.rfl)).subset (hit_count _ _ _)
    rintro _ rfl
    exact ⟨r,rfl,Cyl r n,by rw [Cyl,lo_tab]; exact refl _,(b _ _).mpr rfl,own _ _⟩
  have l := ll (stretch_mono _ v) (cap_mono m u n)
  rw [stretch_s] at l
  have e := strictR (pow n) (pow_pos n)
  rw [p0] at e
  exact nlt l e

def readings (q : Op M) (B x : Real M) := Listing.run q (data B x)

theorem hit_open (q : Op M) (B : Real M) (j n w : N M) :
    Overt (fun x => Hit (readings q B x) j n w) := by
  rintro x ⟨r,e,u,l,b,c⟩
  have a := (Consumer.listed q _ _).mp (bit_one.mpr b)
  obtain ⟨m,d⟩ := hits_open B q _ x a
  exact ⟨m,fun y h => ⟨r,e,u,l,bit_one.mp ((listed _ _ _).mpr (d y h)),c⟩⟩

theorem hit_prefix (q : Op M) (B x : Real M) (j n : N M) :
    ∃ k, ∀ y, Agree x y k → ∀ w, Hit (readings q B x) j n w → Hit (readings q B y) j n w := by
  obtain ⟨u,l⟩ := hit_count (readings q B x) j n
  let P := fun i k => ∀ y, Agree x y k → Hit (readings q B y) j n (val M u i)
  have d : SeqDef M P := by
    intro Γ A i k a b
    apply allR
    let y := RV.view (V.last A)
    exact (agreeD (RV.const x) y b.up).imp (hitD (runD q (dataD B y)) (Num.const _)
      (Num.const _) (Num.val (V.const u) a.up))
  let f := fun i => minim (P i)
  have t : Inside f := graph_exists (minD (P:=fun z => P (asN M z))
    (d (Num.norm (V.root M)).up (Num.norm (V.last (base M)))))
  obtain ⟨k,b⟩ := finite_bound t (charge (readings q B x) j n)
  refine ⟨k,fun y e w a => ?_⟩
  obtain ⟨i,p,rfl⟩ := (l.2 w).mp a
  have r : P i (f i) := (min_spec (d.row i) (hit_open q B j n _ x (l.has p))).1
  exact r y (e.mono (b _ p))

theorem budget_everywhere (d : Small D)
    (v : ∀ x, ¬AllOpen D x → readings q B x = Listing.graph (a x)) (x : Real M) :
    Budget (readings (pull q) B x) := by
  intro j n
  obtain ⟨k,f⟩ := hit_prefix (pull q) B x j n
  obtain ⟨y,h,g⟩ := meet_good d x k
  exact ll (stretch_mono _ ((hit_count _ _ _).subset (hit_count _ _ _) (f y h)))
    ((pull_spec (v y g)).1 j n)

/-- On the first coordinate take any internal table of tapes, with repetitions
allowed. The second coordinate is an independent fair word. The product
bound includes rows belonging to the exceptional set. -/
theorem joint_pull_budget (d : Small D)
    (v : ∀ x, ¬AllOpen D x → readings q B x = Listing.graph (a x))
    (T : M.obj) (j m n : N M) :
    let Q := fun i => Hit (readings (pull q) B (entry M T i)) j n
    stretch (count (Joint.Pairs Q (pow m))) (S j) ≤ pow (plus m n) := by
  let Q := fun i => Hit (readings (pull q) B (entry M T i)) j n
  have z : SeqDef M Q := fun i w => hitD (runD (pull q)
    (dataD B (entryD (V.const T) i))) (Num.const _) (Num.const _) w
  have g := Joint.pairs_paid z (n:=n) (fun _ _ => hit_level) (pow m) (S j)
    (fun _ _ => budget_everywhere d v _ _ _)
  simp only [pow,stretch_assoc]
  exact g

end RR.Internal.Consumer
