import CEAccepted
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

/-- A maximal member of a coded finite poset of sets. -/
theorem maximal (s : Small M a) (h : M.mem b a) :
    ∃ y, M.mem y a ∧ ∀ x, M.mem x a → M.sub y x → M.sub x y := by
  have v : ∀ t, M.mem t a → ∃ y, M.mem y a ∧ M.sub t y ∧
      ∀ x, M.mem x a → M.sub y x → M.sub x y := by
    apply inductionSet (p:=fun d => ∀ t, M.mem t a → ∃ y, M.mem y a ∧ M.sub t y ∧
      ∀ x, M.mem x d → M.sub y x → M.sub x y) _ s _ _
    · ob
    · exact fun t ht => ⟨t,ht,subrefl _,fun _ he => (M.empty_spec _ he).elim⟩
    intro d z _ hz ih t ht
    obtain ⟨y,hy,u,k⟩ := ih t ht
    by_cases e : M.sub y z
    · obtain ⟨w,hw,l,j⟩ := ih z hz
      refine ⟨w,hw,subtrans (subtrans u e) l,fun x hx m => ?_⟩
      rcases (mem_add _ _ _).mp hx with h|rfl
      · exact j x h m
      · exact l
    · refine ⟨y,hy,u,fun x hx m => ?_⟩
      rcases (mem_add _ _ _).mp hx with h|rfl
      · exact k x h m
      · exact (e m).elim
  obtain ⟨y,hy,_,k⟩ := v b h
  exact ⟨y,hy,k⟩

def Squaring (M : Model.{u}) (a r : M.obj) (n : N M) (f : M.obj) :=
  read M f M.empty = r ∧ ∀ i : N M, i < n →
    read M f (S i).v = mul M a a (read M f i.v) (read M f i.v)
theorem extend_square {r f : M.obj} {n : N M} (h : Squaring M a r n f) :
    ∃ g, Squaring M a r (S n) g ∧
      read M g (S n).v = mul M a a (read M f n.v) (read M f n.v) := by
  let p := fun i => if i = (S n).v then mul M a a (read M f n.v) (read M f n.v) else read M f i
  have d : V (base M) p := by unfold p; qo
  let g := graph M M.omega p
  have old (i : N M) (l : i ≤ n) : read M g i.v = read M f i.v := by
    rw [show read M g i.v = p i.v from read_graph d i.ok]
    exact ite_eq_right fun e => ne_of_lt (ltS.mpr l) (N.ext e)
  have last : read M g (S n).v = mul M a a (read M f n.v) (read M f n.v) :=
    (read_graph d (S n).ok).trans (ite_eq_left rfl)
  refine ⟨g,⟨(old 0 (zle _)).trans h.1,?_⟩,last⟩
  intro i hi; rw [old _ (ltS.mp hi)]
  rcases ltS.mp hi with rfl|k
  · exact last
  · rw [old _ (Sle.mpr k),h.2 _ k]

theorem all_squares (a r : M.obj) (n : N M) : ∃ f, Squaring M a r n f := by
  apply D.ind (r:=fun n => ∃ f, Squaring M a r n f) _ _ _ n
  · unfold Squaring mul rel; qo
  · exact ⟨graph M M.omega (fun _ => r),read_graph (V.const _) (N.ok (0 : N M)),
      fun i h => (lt0 i h).elim⟩
  · rintro i ⟨f,h⟩; obtain ⟨g,k,_⟩ := extend_square h; exact ⟨g,k⟩

variable {I : Type u} {F : I → Form M} {E : I → I → M.obj → Prop} {i : I} {r : M.obj}
/-- Iteration uses model lengths. A maximal attained power cannot grow
further, since its square has a trace with one additional row. -/
theorem Laws.stabilize (L : Laws F E) (h : E i i r) (m : Refl M (F i).car r) :
    ∃ (n : N M) (f : M.obj), Squaring M (F i).car r n f ∧
      let t := read M f n.v
      E i i t ∧ Refl M (F i).car t ∧ M.sub r t ∧ mul M (F i).car (F i).car t t = t := by
  let a := (F i).car
  let P := fun t => E i i t ∧ Refl M a t ∧ M.sub r t ∧
    ∃ (n : N M) (f : M.obj), Squaring M a r n f ∧ t = read M f n.v
  have d : D (base M) P := by
    unfold P; apply D.and (L.internal _ _)
    unfold Refl Squaring mul rel; qo
  obtain ⟨W,p⟩ := sep (M.power (prod M a a)) d
  have finite := ((F i).small.product (F i).small).power.down
    (b:=W) (fun _ e => ((p _).mp e).1)
  have introW (t) (u : P t) : M.mem t W :=
    (p _).mpr ⟨(M.power_spec _ _).mpr (L.valid u.1).typed,u⟩
  obtain ⟨g,w⟩ := all_squares a r 0
  have base' := introW r ⟨h,m,subrefl _,0,g,w,w.1.symm⟩
  obtain ⟨t,ht,big⟩ := maximal finite base'
  obtain ⟨_,e,k,v,n,f,s,y⟩ := (p t).mp ht
  have q := L.valid e
  have grow : M.sub t (mul M a a t t) :=
    q.mono fun x _ u => (q.mulAt q).mpr ⟨x,k _ (q.at u).1,u⟩
  obtain ⟨f',s',y'⟩ := extend_square s
  rw [← y] at y'
  have next' := introW _ ⟨L.comp e e,fun x hx => (q.mulAt q).mpr ⟨x,k _ hx,k _ hx⟩,
    subtrans v grow,S n,f',s',y'.symm⟩
  refine ⟨n,f,s,?_⟩
  dsimp only; rw [← y]
  exact ⟨e,k,v,subeq (big _ next' grow) grow⟩
end CE321
