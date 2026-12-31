import MartinLR.RequestPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K : Real M} {i j k l n m d w v : N M}

namespace Requests
open Blocks
variable {T H : N M → Prop}

def Read (T : N M → Prop) (j n i : N M) (x : Real M) :=
  Report T n i ∧ Valid i ∧ row i = j ∧ Cylinder i x

theorem readD (g : Check o T) (j n : N M) : ChoiceDef M (Read T j n) :=
  fun a x => (reportD g (Num.const n) a).and ((validP a).and
    ((a.hi.lo.eq (Num.const _)).and (inCylD x a.hi.hi)))

theorem readStages (g : Check (bit B) T) :
    Stages B (fun j n => Any (Read T j n) n) := by
  constructor
  · rintro j n r s a ⟨i,l,q,t,v,b⟩
    exact ⟨i,l,q,t,v,cylL (ll (length_le _) (.inr l)) _ _ a b⟩
  · rintro _ s n l _ ⟨i,b,⟨v,t,z,d⟩,c⟩
    exact ⟨i,tll b l,⟨ll v l,t,tll z l,d⟩,c⟩
  apply checkSome _ ident.right.left
  exact (reportPC g ident.left.right.left ident.right).both ((validPC ident.right).both
    ((Check.eq ident.right.right.left ident.left.left).both
      (inCylPC ident.left.right.right ident.right.right.right)))

theorem readPrice (g : Check o T) (p : LocalPred M H) (e : ∀ i, H i ↔ ∃ t, T (cp i t))
    (j n : N M) :
    stretch (size (Any (Read T j n) n) n) (rebate j) ≤ stretch (price H n n) (S (S 0)) := by
  apply charge_price (readD g j n) p
  intro i l
  by_cases b : ∃ x, Read T j n i x
  · obtain ⟨_,⟨_,a,_,t⟩,v,r,_⟩ := b
    have q := balance v (.inr l)
    rw [r] at q
    rw [Blocks.rate,ite_eq_left ((e i).mpr ⟨a,t⟩),←q]
    exact stretch_mono _ (size_mono (fun x => readD g j n (Num.const _) x)
      (cylR i) _ (fun _ h => h.2.2.2))
  rw [size_none (P:=Read T j n i) (fun x v => b ⟨x,v⟩),zero_stretch]
  exact zle _

theorem covers (h : Listed B H) (b : Budget U) (l : ∀ i, TrueTag U i → H i)
    (p : ∀ n, price H n n ≤ stretch (pow n) d) :
    ∃ W, TLe W B ∧ Normal W ∧ (∀ j x, OpenAt U j x → OpenAt W j x) ∧
      ∀ j n, stretch (charge W j n) (rebate j) ≤ stretch (pow n) (S (S d)) := by
  have f : LocalPred M H := h.pred
  obtain ⟨T,g,e⟩ := h
  obtain ⟨W,w,v,t⟩ := (readStages g).realize
  refine ⟨W,w,v,?_,?_⟩
  · intro j x z
    obtain ⟨a,q,c⟩ := true_hits b z
    obtain ⟨k,s⟩ := (e _).mp (l _ q)
    let i := tag j a
    apply stage_open (n:=plus (tri (S i)) (S k)) x
    apply (t _ _ _).mpr
    refine ⟨i,Sle.mp (ll (leT _) (leP _ _)),⟨leP _ _,k,Sle.mp (leQ _ _),s⟩,
      q.1,row_tag _ _,?_⟩
    simpa only [Cylinder,i,word_tag] using c
  intro j n
  change stretch (size (stage W j n) n) _ ≤ _
  rw [size_ext (t _ _)]
  apply ll (readPrice g f e _ _)
  have z := stretch_mono (S (S (0:N M))) (p n)
  rwa [←stretch_assoc,ps,ps,p0] at z

end Requests

open Blocks Requests

/-- Upper mass bounded by 2^d times 2^(-floor((j+1)/2)), with one
oracle program for the entire sequence. -/
def HalfBudget (W : Real M) (d : N M) :=
  ∀ j n, stretch (charge W j n) (rebate j) ≤ stretch (pow n) d

theorem LR.upper_test (lr : ∀ z, MartinLof B z → MartinLof A z) (u : UniformOpen A U) (b : Budget U) :
    ∃ W d, TLe W B ∧ Normal W ∧ (∀ j x, OpenAt U j x → OpenAt W j x) ∧
      HalfBudget W d := by
  obtain ⟨V,t,p,e⟩ := u.normalize
  have q : Budget V := normal_budget b (fun j x => (e j x).mp)
  have r := listed t p
  obtain ⟨Q,d,_,_,_,y,l,g⟩ := tag_cover lr r (request_price r.pred q)
  obtain ⟨W,s,v,c,j⟩ := covers y q l (fun n => g n n (refl _))
  exact ⟨W,S (S d),s,v,fun i x a => c i x ((e _ _).mpr a),j⟩

/-- Paper level n goes to 2n + 2d. Both level numbers here start at zero. -/
def index (d j : N M) := S (ev (plus d j))

theorem indexPC (o : Fn M) (d : N M) : Computes o (index d) :=
  (((kon d).add ident).add ((kon d).add ident)).succ

theorem reindex (h : TLe U A) (d : N M) :
    ∃ V, TLe V A ∧
      (∀ j x, OpenAt V j x ↔ OpenAt U (index d j) x) ∧
      ∀ j n, charge V j n = charge U (index d j) n := by
  have t := Computes.ap h (((indexPC (bit A) d).ap ident.left).pair ident.right)
  obtain ⟨V,s,e⟩ := check_real (Check.eq t (kon 1))
  have q (j w) : Mark V j w ↔ Mark U (index d j) w := by
    simpa only [Mark,lo_cp,hi_cp,bit_one] using e (cp j w)
  refine ⟨V,s,fun j x => ?_,fun j n => ?_⟩
  · simp only [OpenAt,q]
  have v : Hit V j n = Hit U (index d j) n := by
    funext a
    simp only [Hit,q]
  rw [charge,charge,v]

theorem index_ge (d j : N M) : j ≤ index d j :=
  ll (leQ d j) (ll (leP _ _) (.inr (next _)))

theorem HalfBudget.indexed (p : HalfBudget W d) (j n : N M) :
    stretch (charge W (index d j) n) (S j) ≤ pow n := by
  have t := p (index d j) n
  rw [index,rebate_odd,←ps,comm d (S j),stretch_assoc] at t
  exact cancel_stretch t

theorem LR.reindexed (lr : ∀ z, MartinLof B z → MartinLof A z) (u : UniformOpen A U) (b : Budget U) :
    ∃ d V W, TLe V A ∧ TLe W B ∧ Budget V ∧ Budget W ∧
      (∀ j x, OpenAt V j x ↔ OpenAt U (index d j) x) ∧
      ∀ j x, OpenAt V j x → OpenAt W j x := by
  obtain ⟨X,q,_,a⟩ := u.normalize
  obtain ⟨Y,d,t,_,c,l⟩ := LR.upper_test lr u b
  obtain ⟨V,v,e,_⟩ := reindex q d
  obtain ⟨W,w,f,h⟩ := reindex t d
  have g (j x) := (e j x).trans (a _ _)
  have p : Budget W := fun j n => by rw [h];exact l.indexed _ _
  have incl (j x) (z : OpenAt V j x) := (f _ _).mpr (c _ _ ((g _ _).mp z))
  exact ⟨d,V,W,v,w,normal_budget p incl,p,g,incl⟩

/-- Reusable finite-projection interface. The stronger oracles may be
chosen independently. Containment holds for all tapes on every level. -/
theorem LR.upper_witness (lr : ∀ z, MartinLof B z → MartinLof A z) (g : TLe A x) (p : TLe B y) (z : ¬MartinLof A r) :
    ∃ V W, UniformOpen x V ∧ UniformOpen y W ∧ Budget W ∧
      ∀ j, OpenAt V j r ∧ ∀ s, OpenAt V j s → OpenAt W j s := by
  obtain ⟨U,v,_,q⟩ := universal A
  have bad := not_not.mp fun a => z ((q r).mpr a)
  obtain ⟨d,V,W,u,w,_,b,e,h⟩ := LR.reindexed lr (uniform_of_le U) v
  exact ⟨V,W,uniform_of_le (u.trans g),uniform_of_le (w.trans p),b,
    fun j => ⟨(e _ _).mpr (bad _),h j⟩⟩

/-- Direct consumer of the capture field of the fixed-minimum reduction.
One shift works simultaneously for all tapes and all internal levels. -/
theorem LR.upper_captured (lr : ∀ z, MartinLof B z → MartinLof A z)
    (p : TLe B y) (z : ∀ n, OpenAt (Joint.test A) n r) :
    ∃ d V W, TLe V A ∧ TLe W y ∧ Budget V ∧ Budget W ∧
      (∀ j s, OpenAt V j s ↔ OpenAt (Joint.test A) (index d j) s) ∧
      ∀ j, OpenAt V j r ∧ ∀ s, OpenAt V j s → OpenAt W j s := by
  obtain ⟨t,b,_⟩ := universal A
  obtain ⟨d,V,W,u,w,a,g,e,h⟩ := LR.reindexed lr (uniform_of_le t) b
  exact ⟨d,V,W,u,w.trans p,a,g,e,fun j => ⟨(e _ _).mpr (z _),h j⟩⟩

/-- Positivity in the same strict dyadic cap language used by recurrence. -/
theorem Positive.cap (h : Positive U d) :
    ∃ k, k < pow d ∧ Cap U d k := by
  obtain ⟨k,z⟩ := apart (Sle.mpr (pow_pos d))
  have q : pow d = plus 1 k := z
  have e : k < pow d := by rw [q,comm,show (1:N M) = S 0 from rfl,ps,p0];exact next _
  refine ⟨k,e,fun n => ?_⟩
  have u : pow n = plus (size (LeftIn U n) n) (charge U 0 n) := by
    apply (size_all M n).symm.trans
    exact size_add (leftR U n) (stageR U 0 n) (leftL _ _)
      (fun _ a b => a b) (fun r => ⟨fun _ => (em (stage U 0 n r)).symm,fun _ => trivial⟩)
  have a := congrArg (fun x => stretch x d) u
  change stretch (pow n) d = stretch (plus _ _) d at a
  rw [scaled_pow,q,stretch_add,stretch_add] at a
  apply drop_add (a:=pow n)
  exact ll (sum_mono (h n) (refl _)) (.inl a.symm)

/-- The input and output opens are the complements of the two classes.
Both classes have explicit positive lower mass and the second is a subclass. -/
theorem LR.positive_subclass (lr : ∀ z, MartinLof B z → MartinLof A z)
    (a : UniformOpen A U) (l : k < pow d) (p : Cap U d k) :
    ∃ Q e c, TLe Q B ∧ Normal Q ∧ c < pow e ∧ Cap Q e c ∧
      ∀ x, ¬OpenAt Q 0 x → ¬OpenAt U 0 x := by
  obtain ⟨V,u,_,v⟩ := a.normalize
  obtain ⟨Q,e,t,q,h,s⟩ := subclass lr u l (cap_mono (fun x => (v _ x).mp) p)
  obtain ⟨c,f,g⟩ := h.cap
  exact ⟨Q,e,c,t,q,f,g,fun x z j => s x z ((v 0 x).mpr j)⟩

end MartinLR
