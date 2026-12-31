import MartinLR.TagBudget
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

namespace Blocks
variable {H T : N M → Prop}

def Listed (A : Real M) (H : N M → Prop) :=
  ∃ R : N M → Prop, Check (bit A) R ∧ ∀ i, H i ↔ ∃ t, R (cp i t)

theorem Listed.pred (h : Listed A H) : LocalPred M H := by
  obtain ⟨R,g,e⟩ := h
  intro Γ C i a
  apply D.congr _ (fun _ => (e _).symm)
  apply D.exN
  exact g.localPred (a.up.cp (Num.norm (IU823FO.V.last _)))

def Report (R : N M → Prop) (n i : N M) :=
  tri (S i) ≤ n ∧ ∃ t, t < n ∧ R (cp i t)

theorem reportPC (h : Check o T) (v : Computes o a) (z : Computes o b) :
    Check o (fun t => Report T (a t) (b t)) := by
  apply (Check.le (triPC z.succ) v).both
  apply checkSome _ v
  exact h.pre ((z.ap ident.left).pair ident.right)

theorem reportD (h : Check o T) : SeqDef M (Report T) := by
  intro Γ C i j a b
  simpa only [lo_cp,hi_cp] using (reportPC h ident.left ident.right).localPred (a.cp b)

theorem reports (h : Check (bit A) T) :
    Stages A (fun _ n => Any (blocks (Report T n)) n) := by
  constructor
  · rintro _ n r s a ⟨i,l,⟨b,e⟩,d⟩
    exact ⟨_,l,⟨b,e⟩,blockL i _ _ (a.mono (ll (fits i) b)) d⟩
  · rintro _ s n l _ ⟨i,b,⟨v,t,z,d⟩,c⟩
    exact ⟨i,tll b l,⟨ll v l,t,tll z l,d⟩,c⟩
  apply checkSome _ ident.right.left
  exact (reportPC h ident.left.right.left ident.right).both
    (blockPC ident.right ident.left.right.right)

theorem opened (h : Listed A H) :
    ∃ U, TLe U A ∧ (∀ x, OpenAt U 0 x ↔ ∃ i, H i ∧ ZeroBlock i x) ∧
      ∀ n, charge U 0 n ≤ price H n n := by
  obtain ⟨R,g,e⟩ := h
  obtain ⟨U,u,_,p⟩ := (reports g).realize
  refine ⟨U,u,fun x => ?_,fun n => ?_⟩
  · rw [covered]
    constructor
    · rintro ⟨n,v⟩
      obtain ⟨i,_,⟨_,t,_,z⟩,b⟩ := (p _ _ _).mp v
      exact ⟨i,(e _).mpr ⟨t,z⟩,b⟩
    rintro ⟨i,t,z⟩
    obtain ⟨j,d⟩ := (e _).mp t
    exact ⟨plus (tri (S i)) (S j),(p _ _ _).mpr
      ⟨i,Sle.mp (ll (leT _) (leP _ _)),⟨leP _ _,j,Sle.mp (leQ _ _),d⟩,z⟩⟩
  change size (stage U 0 n) n ≤ _
  rw [size_ext (p _ _)]
  have hp : LocalPred M H := Listed.pred (A:=A) ⟨R,g,e⟩
  have d : LocalPred M (Report R n) := fun a => reportD g (Num.const n) a
  have q : ∀ i, i < n → stretch (size (blocks (Report R n) i) n) 0 ≤
      stretch (rate H n i) 0 := by
    intro i _
    rw [stretch_zero,stretch_zero]
    by_cases t : Report R n i
    · obtain ⟨b,j,_,c⟩ := t
      rw [rate,ite_eq_left ((e _).mpr ⟨j,c⟩),←blockSize b]
      exact size_mono (fun x => blocksD d (Num.const _) x)
        (fun x => blockD (Num.const _) x) _ (fun _ a => a.2)
    rw [size_none (P:=blocks (Report R n) i) (fun _ z => t z.1)]
    exact zle _
  simpa only [stretch_zero] using charge_price (blocksD d) hp q

/-- A finite certificate of coverage of a whole block, with no query
to the lower enumeration. -/
def Cert (U : Real M) (i n : N M) :=
  tri (S i) ≤ n ∧ ∀ w, w < S (lastWord n) →
    Level n w ∧ ZeroBlock i (sample w) → stage U 0 n (sample w)

def Excluded (U : Real M) (i : N M) := ∀ x, ZeroBlock i x → OpenAt U 0 x

theorem cert_iff (U : Real M) (i : N M) : Excluded U i ↔ ∃ n, Cert U i n := by
  constructor
  · intro h
    let P := fun n x => tri (S i) ≤ n ∧ (ZeroBlock i x → stage U 0 n x)
    have dp : ChoiceDef M P := fun n x => ((Num.const _).le n).and
      ((blockD (Num.const _) x).imp (stageD (RV.const _) (Num.const _) n x))
    have lp (n) : Local n (P n) := fun _ _ a e => ⟨e.1,fun z =>
      stageL U 0 n _ _ a (e.2 (blockL i _ _
        (fun j u => (a j (tll u (ll (fits _) e.1))).symm) z))⟩
    have z (x) : ∃ n, P n x := by
      by_cases e : ZeroBlock i x
      · obtain ⟨m,y⟩ := (covered _ _ _).mp (h _ e)
        exact ⟨plus (tri (S i)) m,leP _ _,fun _ => stage_mono (leQ _ _) _ y⟩
      exact ⟨tri (S i),refl _,fun a => (e a).elim⟩
    obtain ⟨n,e⟩ := bounded_stage dp lp
      (fun _ _ a _ b => ⟨ll b.1 a,fun q => stage_mono a _ (b.2 q)⟩) z
    exact ⟨n,(e U).1,fun w _ g => (e (sample w)).2 g.2⟩
  rintro ⟨n,b,h⟩ x g
  have l : Level n (Cyl x n) := ⟨x,rfl⟩
  have a := agreeCyl (sample_mem (Cyl x n))
  have t := h _ (ltS.mpr (level_le _ _ l)) ⟨l,blockL i _ _ (a.mono (ll (fits _) b)) g⟩
  exact stage_open _ (stageL U 0 n _ _ (fun i u => (a i u).symm) t)

theorem excluded_listed (g : TLe U B) (d : Normal U) : Listed B (Excluded U) := by
  refine ⟨fun z => Cert U (lo z) (hi z),?_,fun i => ?_⟩
  · apply (Check.le (triPC ident.left.succ) ident.right).both
    apply checkEvery _ (lastWordPC ident.right).succ
    have a := (levelPC ident.left.right ident.right).both
      (blockPC ident.left.left ident.right) (o:=bit B)
    have b := d.check g (kon 0) ident.left.right ident.right
    exact (a.both b.neg).neg.congr fun _ => by simp
  simpa only [lo_cp,hi_cp] using cert_iff U i

theorem one_lt_two (M : Model.{u}) : (1 : N M) < pow 1 := by
  rw [pow,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
  exact next _

/-- Bounded-weight cover for arbitrary c.e. sets of labelled requests.
The tag cp l z has weight 2^(-l). No uniqueness restriction on l. -/
theorem tag_cover (lr : ∀ z, MartinLof B z → MartinLof A z) (h : Listed A H)
    (b : ∀ n, stretch (price H n n) 1 ≤ pow n) :
    ∃ Q d, TLe Q B ∧ Normal Q ∧ Positive Q d ∧ Listed B (Excluded Q) ∧
      (∀ i, H i → Excluded Q i) ∧
      ∀ m n, m ≤ n → price (Excluded Q) m n ≤ stretch (pow n) d := by
  obtain ⟨U,t,e,r⟩ := opened h
  obtain ⟨Q,d,u,v,g,l⟩ := subclass lr t (one_lt_two _) (fun n => ll (stretch_mono _ (r n)) (b n))
  have y := excluded_listed u v
  exact ⟨Q,d,u,v,g,y,fun i a x z => not_not.mp fun p => l x p ((e x).mpr ⟨i,a,z⟩),
    fun _ _ k => price_bound y.pred g (fun _ w => w) k⟩

end Blocks
end MartinLR
