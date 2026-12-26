import CondAccount

namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 12000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d e f g i j k l n m z p q r s t u v w x y : BN M}
local infixl:70 " ⊠ " => h.vmul
local instance : Std.Associative h.stakeAdd := ⟨h.st_assoc⟩
local instance : Std.Commutative h.stakeAdd := ⟨h.st_comm⟩
local instance : Std.Associative h.vmul := ⟨h.vm_assoc⟩
local instance : Std.Commutative h.vmul := ⟨h.vm_comm⟩
local instance : Trans (stakeLe (M:=M)) (stakeLe (M:=M)) (stakeLe (M:=M)) := ⟨st_trans⟩
variable {A B C D F G H I K L O Q R X Y U W J T P E' Z' : V}
include h


variable {i' j' m' n' x' y' z' u' v' : V}

variable {R' W' P' B' p' : V}

def CWalker (R R' x p U W K : V) (m l t s : BN M) :=
  ∀ j k e : BN M, m ≼ j → j ⊞ S k = l → ∀ A D,
    CSlice M j.val x U A → CSlice M j.val x W D → VLive M K (S k).val A D e.val p →
    h.CAccount R R' x m.val t s j e →
    ∃ B C, ∃ v : BN M, CSlice M (S j).val x U B ∧ CSlice M (S j).val x W C ∧
      VLive M K k.val B C v.val p ∧ h.CAccount R R' x m.val t s (S j) v

theorem cc_trace_types {a b g : V} (e : M.AddTrace a g b ∨ M.AddTrace b g a) :
    M.E a M.N ∧ M.E b M.N := by
  rcases e with ⟨_,f,u,v,_⟩|⟨_,f,u,v,_⟩
  · exact ⟨(h.app_mem f u).2,(h.app_mem f v).2⟩
  exact ⟨(h.app_mem f v).2,(h.app_mem f u).2⟩

theorem cc_walker (z : Z ≺ r) (ln : l ≼ n)
    (fld : h.CField I P O n B) (fld' : h.CField I P' O n B')
    (app : M.App B i' U) (app' : M.App B' i' W)
    (fit : h.CFit R I B O m.val l.val r t d) (fit' : h.CFit R' I B' O m.val l.val r t d)
    (wu : h.CWide l.val x' U d r) (ww : h.CWide l.val x' W d r)
    (hx : M.E x' h.tape) (no : ¬ M.E x' O) (pu : M.E p' U) (pw : M.E p' W) (px : M.Sub p' x')
    (clock : ∀ j i : BN M, S j ⊞ i = l → ∀ p, M.E p (h.space n.val M.two) →
      (M.App H i.val p ↔ M.App p j.val (M.succ M.zero)))
    (quotes : VQuotes M (h.space n.val M.two) T s.val L)
    (step : ∀ i A D e x, VLive M K (M.succ i) A D e x → VTransit M L H K i A D e x)
    (read : ∀ j, M.E j M.N → ∃ b : BN M, M.App R (M.op (M.op j t.val) x') b.val)
    (read' : ∀ j, M.E j M.N → ∃ b : BN M, M.App R' (M.op (M.op j t.val) x') b.val) :
    h.CWalker R R' x' p' U W K m l t s := by
  intro j k e mj eq A D sl sl' live log
  have sk : S j ⊞ k = l := by rw [h.st_sadd,← h.st_succ];exact eq
  have jl : j ≺ l := h.st_sle.mp (by rw [← sk]; exact h.st_grow _ _)
  obtain ⟨Y,C,F,G,y,f,a,b,g,w,v,ya,fb,hg,gap,sq,hv,_,inc,nxt⟩ := step _ _ _ _ _ live
  obtain ⟨ha,hb⟩ := h.cc_trace_types gap
  let a' : BN M := ⟨a,ha⟩
  let b' : BN M := ⟨b,hb⟩
  let g' : BN M := ⟨g,hg⟩
  let v' : BN M := ⟨v,hv⟩
  obtain ⟨x,xr⟩ := read _ j.property
  obtain ⟨u,ur⟩ := read' _ j.property
  obtain ⟨l1,d1,r1⟩ := h.cc_quote (a:=a') z fld app fit wu hx no pu px ln mj jl
    (clock _ _ sk) sl y quotes ya xr
  obtain ⟨l2,d2,r2⟩ := h.cc_quote (a:=b') z fld' app' fit' ww hx no pw px ln mj jl
    (clock _ _ sk) sl' f quotes fb ur
  obtain ⟨i,trim⟩ := h.cc_trim x u
  have rel : h.VGap a' b' g' := gap.imp
    (fun l => Subtype.ext (h.st_val a' g' l).symm) (fun l => Subtype.ext (h.st_val b' g' l).symm)
  have debit := h.cc_debit l1 l2 trim rel
  rw [h.vm_val g' g' sq] at inc
  have inc' : g' ⊠ g' ⊞ v' = e := Subtype.ext (h.st_val _ v' inc).symm
  obtain ⟨J,b,jl',jb,cr⟩ := log
  obtain ⟨Z',new,endv⟩ := h.cc_log_step jl' jb xr ur trim
  have acc : h.CAccount R R' x' m.val t s (S j) v' := ⟨Z',_,new,endv,h.cc_pay cr inc' debit⟩
  rcases nxt with ⟨bit,q⟩|⟨bit,q⟩
  · exact ⟨Y,F,v',d1 bit,d2 bit,q,acc⟩
  exact ⟨C,G,v',r1 bit,r2 bit,q,acc⟩


def CLimit (R D x : V) (m l t : BN M) :=
  ∃ G, ∃ b : BN M, h.CLog R D x m.val t.val l.val G ∧ M.App G l.val b.val ∧ b ≼ t ⊠ t

theorem cc_finish (walk : h.CWalker R R' x' p' U W K m l t s)
    (ps : Z ≺ s) (sl : CSlice M m.val x' U U) (sr : CSlice M m.val x' W W)
    (eq : m ⊞ k = l) (start : VLive M K k.val U W (s ⊠ s).val p') :
    h.CLimit R R' x' m l t := by
  obtain ⟨D,d⟩ := h.cc_account_graph R R' x' m.val t s
  let ok := fun i => ∀ j e A B, M.E j M.N → M.E e M.N → M.Sub m.val j → M.AddTrace j i l.val →
    CSlice M j x' U A → CSlice M j x' W B → VLive M K i A B e p' → M.App D j e →
    ∃ v, M.E v M.N ∧ M.App D l.val v
  have base : h.CAccount R R' x' m.val t s m (s ⊠ s) := by
    obtain ⟨G,a,b⟩ := h.cc_log_zero R R' x' m.val t.val
    refine ⟨G,Z,a,b,?_⟩
    unfold CCredit
    rw [h.vm_zz,h.st_zadd,h.vm_comm]
    exact fun _ e => e
  suffices r : ok k.val by
    have tr : M.AddTrace m.val k.val l.val := by rw [← eq]; exact h.st_trace _ _
    obtain ⟨e,he,u⟩ := r _ _ _ _ m.property (s ⊠ s).property (fun _ v => v) tr sl sr start
      ((d _ _).mpr base)
    obtain ⟨G,v,g,a,le⟩ := (d l ⟨e,he⟩).mp u
    exact ⟨G,v,g,a,h.vm_cancel (h.vm_pos ps ps) (st_trans (h.st_grow _ _) le)⟩
  refine h.nat_ind ok (by unfold ok CSlice Same Sub AddTrace VLive;zf_form) ?_ ?_ k.property
  · intro j e A B hj he _ tr _ _ _ u
    have q := h.st_val ⟨j,hj⟩ Z tr
    rw [h.st_zero] at q
    exact ⟨e,he,by rw [q];exact u⟩
  intro i hi ih j e A B hj he mj tr a b c w
  let v : BN M := ⟨j,hj⟩
  let u : BN M := ⟨i,hi⟩
  have jl : v ⊞ S u = l := Subtype.ext (h.st_val v (S u) tr).symm
  obtain ⟨Y,G,q,y,g,live,acc⟩ := walk v u ⟨e,he⟩ mj jl A B a b c ((d v ⟨e,he⟩).mp w)
  have eq' : S v ⊞ u = l := by rw [h.st_sadd,← h.st_succ];exact jl
  have step : M.AddTrace (S v).val u.val l.val := by rw [← eq'];exact h.st_trace _ _
  exact ih _ _ _ _ (S v).property q.property (fun _ e => h.succ.mpr (.inl (mj _ e))) step
    y g live ((d _ _).mpr acc)

theorem cc_init_slice (f : h.CField I P O n B) (mn : m ≼ n)
    (_x : M.E x' h.tape) (ip : M.App P i' x')
    (past : ∀ i x y, M.App P i x → M.App P i y → M.Same m.val x y) (app : M.App B i' U) :
    CSlice M m.val x' U U := by
  intro p
  refine ⟨?_,And.left⟩
  intro pu
  refine ⟨pu,?_⟩
  obtain ⟨y,yh,py,_,iy⟩ := f.extendsOn _ _ _ app pu
  have fp := h.space_iff.mp (h.pow.mp (h.app_mem f.func app).2 _ pu)
  exact same_join (past _ _ _ ip iy) (same_cut (h.cc_subsame fp yh py) mn)

end
end IU872.ZF.Ops.Model
