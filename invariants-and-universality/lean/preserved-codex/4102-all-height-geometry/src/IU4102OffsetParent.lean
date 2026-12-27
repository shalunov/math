import IU4102OffsetLift
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def OffsetParent (w L A u T b p D k x : V) : Prop :=
  ((¬ ∃ r n, ParentCoord p k r n) ∧ val A b x) ∨
    ∃ r n, ParentCoord p k r n ∧ OffsetLift w L A u T r b D n x

def offsetParentF (w L A u T b p D k x : Nat) : F :=
  alt (both (.imp (ex (ex (parentCoordF (p+2) (k+2) 1 0))) .bot) (valF A b x))
    (ex (ex (both (parentCoordF (p+2) (k+2) 1 0)
      (offsetLiftF (w+2) (L+2) (A+2) (u+2) (T+2) 1 (b+2) (D+2) 0 (x+2)))))

theorem offsetParentS (s : Nat → V) (w L A u T b p D k x : Nat) :
    sat (offsetParentF w L A u T b p D k x) s ↔
      OffsetParent (s w) (s L) (s A) (s u) (s T) (s b) (s p) (s D) (s k) (s x) := by
  simp only [offsetParentF,OffsetParent,orS,andS,sat,exS,parentCoordS,valS,offsetLiftS,Not,push]

def OffsetParents (w L A u T b p m : V) : Prop :=
  ∀ D f k x, val m D f → val f k x → OffsetParent w L A u T b p D k x

def offsetParentsF (w L A u T b p m : Nat) : F :=
  .all <| .all <| .all <| .all <| .imp (valF (m+4) 3 2) <| .imp (valF 2 1 0) <|
    offsetParentF (w+4) (L+4) (A+4) (u+4) (T+4) (b+4) (p+4) 3 1 0

theorem offsetParentsS (s : Nat → V) (w L A u T b p m : Nat) :
    sat (offsetParentsF w L A u T b p m) s ↔
      OffsetParents (s w) (s L) (s A) (s u) (s T) (s b) (s p) (s m) := by
  simp only [offsetParentsF,OffsetParents,sat,valS,offsetParentS,push]

theorem FixedBank.translateParents (H : ZF V)
    {w a L W C E Q P A G K M X B Z u i T j b p : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (hist : OffsetHistory w Z C B E u i T) (ou : ord u)
    (ji : succ j i) (ip : val P i p) (tb : tail u j b) (ba : le b a) :
    ∃ m, SlotMap w Z C b m ∧ ParentAligned B E p i b m ∧
      ∀ n, SlotMap w Z C b n → (OffsetParents w L A u T b p n ↔ n = m) := by
  have ia := (typed h.layout.parents ip).1.1
  have oi := ordMember ha ia
  have oj := ordMember oi (succMem ji)
  have pl := h.layout.plan i j p ip ji
  have prior {k r n : V} (kr : ParentCoord p k r n) :
      r ∈ i ∧ ∃ c, tail u r c ∧ le c b := by
    have rj := (pl.typed k r n kr).2.1
    have or' := leOrd oj rj
    obtain ⟨c,tc⟩ := tailExists H u or'
    exact ⟨(ji r).mpr rj,c,tc,lengthMono H ou oj or' (subOfLe oj rj) tb tc⟩
  have sent (D k : V) (dz : D ∈ Z) (kw : k ∈ w) :
      ∃ x, row C b x ∧ ∀ y, OffsetParent w L A u T b p D k y ↔ y = x := by
    by_cases has : ∃ r n, ParentCoord p k r n
    · obtain ⟨r,n,kr⟩ := has
      obtain ⟨ri,c,tc,cb⟩ := prior kr
      obtain ⟨x,cx,ex'⟩ := h.offsetLift H hw ha lad tw hist ri tc cb ba dz (pl.typed k r n kr).2.2
      refine ⟨x,cx,fun y => ⟨?_,fun e => .inr ⟨r,n,kr,(ex' y).mpr e⟩⟩⟩
      rintro (⟨no,_⟩|⟨r',n',kr',lift'⟩)
      · exact (no ⟨r,n,kr⟩).elim
      · obtain ⟨er,en⟩ := pl.unique k r' n' r n kr' kr
        subst r'; subst n'
        exact (ex' y).mp lift'
    · obtain ⟨x,bx⟩ := total h.defaults ba
      refine ⟨x,h.codes b x bx,fun y => ⟨?_,fun e => .inl ⟨has,e.symm ▸ bx⟩⟩⟩
      rintro (⟨_,by'⟩|⟨r,n,kr,_⟩)
      · exact unique h.defaults by' bx
      · exact (has ⟨r,n,kr⟩).elim
  obtain ⟨m,gm,em⟩ := codedBank (Z := Z) (w := w) H (OffsetParent w L A u T b p)
    (offsetParentF 3 4 5 6 7 8 9 2 1 0) (push w (push L (push A (push u (push T (push b fun _ => p))))))
    (by intros; simp only [offsetParentS,push]) sent
  refine ⟨m,gm,?_,fun n gn => ⟨?_,fun e => e.symm ▸ em⟩⟩
  · intro D U J J' R S f g k l x y dj uj pr ps df ug kx ly
    have allOrNone {k l r n : V} (kr : ParentCoord p k r n) (lw : l ∈ w) :
        ∃ r m, ParentCoord p l r m := by
      obtain ⟨t,q,_,_,_,_,⟨s,sa,tw',qw,sq,st,sq'⟩,_⟩ := (h.parents i p k r n ip).mp kr
      obtain ⟨v,lv⟩ := physicalParentAtChild H hw h.words sa tw' qw sq st sq' lw
      exact ⟨r,v,(h.parents i p l r v ip).mpr lv⟩
    rcases em D f k x df kx with ⟨no,bx⟩|⟨r,n,kr,kp⟩ <;>
      rcases em U g l y ug ly with ⟨no',by'⟩|⟨s,o,ls,lq⟩
    · have e := unique h.defaults by' bx
      subst y
      exact ⟨fun _ => (towerEquiv H tw lad ha ba).1 x (h.codes b x bx),fun _ => .inl ⟨no,no'⟩⟩
    · exact (no (allOrNone ls (typed (typed gm df).2 kx).1)).elim
    · exact (no' (allOrNone kr (typed (typed gm ug).2 ly).1)).elim
    · have e := physicalParentRank H lad h.spaced ((h.parents i p k r n ip).mp kr)
        ((h.parents i p l s o ip).mp ls)
      subst s
      obtain ⟨ri,c,tc,cb⟩ := prior kr
      have ra := ha.1 i ia r ri
      obtain ⟨f',jf⟩ := total ((h.eval D J).mp dj).2.1 ra
      obtain ⟨g',jg⟩ := total ((h.eval U J').mp uj).2.1 ra
      obtain ⟨x',nx⟩ := total (h.typedAt dj jf) (pl.typed k r n kr).2.2
      obtain ⟨y',oy⟩ := total (h.typedAt uj jg) (pl.typed l r o ls).2.2
      have px : HistoryParent p R k r x' := ⟨n,f',kr,(valPast pr).mpr ⟨ri,jf⟩,nx⟩
      have py : HistoryParent p S l r y' := ⟨o,g',ls,(valPast ps).mpr ⟨ri,jg⟩,oy⟩
      have rp := evaluationPast ha ia ((h.eval D J).mp dj).2 pr
      have sp := evaluationPast ha ia ((h.eval U J').mp uj).2 ps
      refine Iff.trans ?_ (h.offsetLiftKernel H hw ha lad tw hist tc cb ba dj uj jf jg nx oy kp lq)
      refine ⟨?_,fun a' => .inr ⟨r,x',y',px,py,a'⟩⟩
      rintro (⟨no,_⟩|⟨r',x₀,y₀,pp,qq,e⟩)
      · exact (no ⟨r,n,kr⟩).elim
      · obtain ⟨er,ex'⟩ := historyParentUnique pl rp.family rp.typedRows pp px
        obtain ⟨_,ey⟩ := historyParentUnique pl sp.family sp.typedRows qq py
        exact er ▸ ex' ▸ ey ▸ e
  · intro en
    apply sameSlots H gn gm
    intro D f g k x y df dg kx ky
    obtain ⟨_,_,e⟩ := sent D k (typed gn df).1 (typed (typed gn df).2 kx).1
    exact ((e x).mp (en D f k x df kx)).trans ((e y).mp (em D g k y dg ky)).symm

end IU4102.Native
