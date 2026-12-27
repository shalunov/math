import MarkThin
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {K Z : V}

/-- Equality in the original quotient after joining the fixed parameter. -/
def Linked (f x y : V) := ∃ v, M.App f x v ∧ M.App f y v

theorem mark_linked (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F)
    (hx : M.E x h.tape) (hy : M.E y h.tape) (hr : M.E r h.tape) (ht : M.E t h.tape)
    (bx : M.Flattens b x r) (by' : M.Flattens b y t) :
    Linked (M:=M) f x y ↔ h.SameDegree r t := by
  obtain ⟨u,_,xu,ux⟩ := a.input.2 _ hx
  obtain ⟨v,_,yv,vy⟩ := a.input.2 _ hy
  obtain ⟨r',bx',ru⟩ := a.joins _ _ xu
  obtain ⟨t',by'',tv⟩ := a.joins _ _ yv
  obtain rfl := h.flat_unique (h.tape_sub _ hr) (h.tape_sub _ ((d.classes _ _).mp ru).1) bx bx'
  obtain rfl := h.flat_unique (h.tape_sub _ ht) (h.tape_sub _ ((d.classes _ _).mp tv).1) by' by''
  rw [← d.kernel _ _ _ _ ru tv]
  constructor
  · rintro ⟨w,xw,yw⟩
    exact (ux _ xw).symm.trans (vy _ yw)
  · rintro rfl
    exact ⟨_,xu,yv⟩

theorem mark_related (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (t : h.TaggedRoster W P H)
    (xi : M.App H (M.op x i) r) (yj : M.App H (M.op y j) s) (e : Linked (M:=M) f x y) :
    h.SameDegree r s := by
  obtain ⟨u,xu,ur⟩ := (t.at_pair _ _ _).mp xi
  obtain ⟨v,yv,vs⟩ := (t.at_pair _ _ _).mp yj
  obtain ⟨w,xw,yw⟩ := e
  obtain ⟨m,bx,mw⟩ := a.joins _ _ xw
  obtain ⟨n,by',nw⟩ := a.joins _ _ yw
  obtain ⟨uv,vu⟩ := h.mark_cross d a p xu yv ((d.classes _ _).mp mw).1
    ((d.classes _ _).mp nw).1 bx by' ((d.kernel _ _ _ _ mw nw).mp rfl)
  have ru := h.mark_record_same ur
  have sv := h.mark_record_same vs
  exact ⟨h.turing_trans ru.1 (h.turing_trans uv sv.2),
    h.turing_trans sv.1 (h.turing_trans vu ru.2)⟩

/-- All marked transitions, with their least instructions. Z stores the
actual ordered pairs of marked inputs. K stores internal natural numbers. -/
structure MarkPairs (W f H J Z K : V) : Prop where
  mem : ∀ x i y j, M.E (M.op (M.op x i) (M.op y j)) Z ↔
    M.E x W ∧ M.E i M.N ∧ M.E y W ∧ M.E j M.N ∧ Linked (M:=M) f x y
  ff : M.IsFun K Z M.N
  eval : ∀ a b r s n, M.E (M.op a b) Z → M.App H a r → M.App H b s →
    (M.App K (M.op a b) n ↔ M.App J (M.op r s) n)
  sub : M.Sub Z (h.prod (h.prod W M.N) (h.prod W M.N))

theorem mark_pairs (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (t : h.TaggedRoster W P H) (e : h.MarkIndex U J) :
    ∃ Z K, h.MarkPairs W f H J Z K := by
  let X := h.prod W M.N
  let pred := fun z => ∃ x i y j, z = M.op (M.op x i) (M.op y j) ∧ Linked (M:=M) f x y
  obtain ⟨Z,ze⟩ := h.sep (h.prod X X) pred (by unfold pred Linked; zf_form)
  have mem (x i y j) : M.E (M.op (M.op x i) (M.op y j)) Z ↔
      M.E x W ∧ M.E i M.N ∧ M.E y W ∧ M.E j M.N ∧ Linked (M:=M) f x y := by
    rw [ze,h.op_mem]
    constructor
    · rintro ⟨⟨a,b⟩,x',i',y',j',u,c⟩
      obtain ⟨l,r⟩ := h.op_inj.mp u
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp l
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp r
      exact ⟨(h.op_mem.mp a).1,(h.op_mem.mp a).2,(h.op_mem.mp b).1,(h.op_mem.mp b).2,c⟩
    · rintro ⟨hx,hi,hy,hj,c⟩
      exact ⟨⟨h.op_mem.mpr ⟨hx,hi⟩,h.op_mem.mpr ⟨hy,hj⟩⟩,x,i,y,j,rfl,c⟩
  let rule := fun z n => ∃ l m r s, z = M.op l m ∧ M.App H l r ∧ M.App H m s ∧ M.App J (M.op r s) n
  have iff (l m r s n) (lr : M.App H l r) (ms : M.App H m s) :
      rule (M.op l m) n ↔ M.App J (M.op r s) n := by
    constructor
    · rintro ⟨l',m',r',s',eq,lr',ms',v⟩
      obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
      obtain rfl := h.app_unique t.ff lr lr'
      obtain rfl := h.app_unique t.ff ms ms'
      exact v
    · exact fun c => ⟨_,_,_,_,rfl,lr,ms,c⟩
  obtain ⟨K,fk,ke⟩ := h.function Z M.N rule (by unfold rule; zf_form) (by
    intro z hz
    obtain ⟨_,x,i,y,j,rfl,c⟩ := (ze z).mp hz
    obtain ⟨hx,hi,hy,hj,_⟩ := (mem _ _ _ _).mp hz
    obtain ⟨r,hr,xr,_⟩ := t.ff.2 _ (h.op_mem.mpr ⟨hx,hi⟩)
    obtain ⟨s,hs,ys,_⟩ := t.ff.2 _ (h.op_mem.mpr ⟨hy,hj⟩)
    obtain ⟨n,v⟩ := (e.domain _ _ hr hs).mpr (h.mark_related d a p t xr ys c).2
    exact ⟨_,(e.typed _ _ _ v).2.2,(iff _ _ _ _ _ xr ys).mpr v,
      fun _ _ w => e.unique _ _ _ _ ((iff _ _ _ _ _ xr ys).mp w) v⟩)
  refine ⟨Z,K,mem,fk,?_,fun z hz => ((ze _).mp hz).1⟩
  intro l m r s n z lr ms
  rw [ke,iff _ _ _ _ _ lr ms]
  exact ⟨fun a => a.2.2,fun w => ⟨z,(e.typed _ _ _ w).2.2,w⟩⟩

end
end IU872.ZF.Ops.Model
