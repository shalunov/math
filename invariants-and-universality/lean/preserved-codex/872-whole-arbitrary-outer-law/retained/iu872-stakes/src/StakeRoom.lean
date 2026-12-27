import StakeCompact

/-! Combinators for actual injection graphs. All compositions, partial
sums and rearrangements below are made by finitary separation. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

def Room (M : Ops V) (X Y : V) := ∃ f, M.Injects f X Y
def Tag (X : V) := h.prod X M.two

variable {X Y W U F G B H f g u v x y n p q : V}
include h

theorem room_rel (P : V → V → Prop) (fo : M.FO (fun z : V × V => P z.1 z.2))
    (tot : ∀ x, M.E x X → ∃ y, M.E y Y ∧ P x y ∧ ∀ t, M.E t Y → P x t → t = y)
    (inj : ∀ x u y, M.E x X → M.E u X → P x y → P u y → x = u) : Room M X Y := by
  obtain ⟨f,ff,e⟩ := h.function X Y P fo tot
  refine ⟨f,ff,?_⟩
  intro x u y s t
  obtain ⟨hx,_,a⟩ := (e _ _).mp s
  obtain ⟨hu,_,b⟩ := (e _ _).mp t
  exact inj _ _ _ hx hu a b

theorem room_sub (sub : M.Sub X Y) : Room M X Y :=
  h.room_rel (fun x y => y = x) (by zf_form)
    (fun x e => ⟨x,sub x e,rfl,fun _ _ a => a⟩) (fun _ _ _ _ _ a b => a.symm.trans b)

theorem room_id (X : V) : Room M X X := h.room_sub (fun _ e => e)

theorem room_join (e : Room M X Y) (t : Room M Y W) : Room M X W := by
  obtain ⟨f,ff,i⟩ := e
  obtain ⟨g,fg,j⟩ := t
  apply h.room_rel (fun x y => ∃ u, M.App f x u ∧ M.App g u y) (by zf_form)
  · intro x hx
    obtain ⟨u,hu,xu,a⟩ := ff.2 x hx
    obtain ⟨v,hv,uv,b⟩ := fg.2 u hu
    refine ⟨v,hv,⟨u,xu,uv⟩,?_⟩
    rintro w _ ⟨l,xl,lw⟩
    exact b w (a _ xl ▸ lw)
  · rintro x y z _ _ ⟨l,xl,lz⟩ ⟨r,yr,rz⟩
    obtain rfl := j _ _ _ lz rz
    exact i _ _ _ xl yr

theorem room_prod (e : Room M X Y) (t : Room M U W) :
    Room M (h.prod X U) (h.prod Y W) := by
  obtain ⟨f,ff,i⟩ := e
  obtain ⟨g,fg,j⟩ := t
  apply h.room_rel (fun x y => ∃ a b c d, x = M.op a b ∧ y = M.op c d ∧
    M.App f a c ∧ M.App g b d) (by zf_form)
  · intro x hx
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hx
    obtain ⟨c,hc,ac,uc⟩ := ff.2 a ha
    obtain ⟨d,hd,bd,ud⟩ := fg.2 b hb
    refine ⟨_,h.op_mem.mpr ⟨hc,hd⟩,⟨_,_,_,_,rfl,rfl,ac,bd⟩,?_⟩
    rintro w _ ⟨_,_,_,_,eq,rfl,u,v⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact h.op_inj.mpr ⟨uc _ u,ud _ v⟩
  · rintro _ _ _ _ _ ⟨_,_,_,_,rfl,rfl,s,t⟩ ⟨_,_,_,_,rfl,eq,u,v⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
    exact h.op_inj.mpr ⟨i _ _ _ s u,j _ _ _ t v⟩

theorem room_tag (e : Room M X Y) : Room M (h.Tag X) (h.Tag Y) :=
  h.room_prod e (h.room_id M.two)

theorem room_sum (a b : BN M) (f g : V)
    (l : M.Injects f a.val X) (r : M.Injects g b.val X)
    (apart : ∀ i j t, M.App f i t → ¬ M.App g j t) :
    Room M (a ⊞ b).val X := by
  let P := fun n t => M.App f n t ∨ ∃ j, M.AddTrace a.val j n ∧ M.App g j t
  have det (i t v) (p : P i t) (q : P i v) : v = t := by
    rcases p with p|⟨j,e,p⟩ <;> rcases q with q|⟨k,d,q⟩
    · exact h.app_unique l.1 q p
    · let z : BN M := ⟨k,(h.nat_props b.property).1 _ (h.app_mem r.1 q).1⟩
      obtain rfl := h.st_val a z d
      exact (h.st_not (a:=a ⊞ z) (b:=a) (h.app_mem l.1 p).1 (h.st_grow a z)).elim
    · let z : BN M := ⟨j,(h.nat_props b.property).1 _ (h.app_mem r.1 p).1⟩
      obtain rfl := h.st_val a z e
      exact (h.st_not (a:=a ⊞ z) (b:=a) (h.app_mem l.1 q).1 (h.st_grow a z)).elim
    · let w : BN M := ⟨j,(h.nat_props b.property).1 _ (h.app_mem r.1 p).1⟩
      let z : BN M := ⟨k,(h.nat_props b.property).1 _ (h.app_mem r.1 q).1⟩
      have eq : w = z := h.st_cancel (Subtype.ext ((h.st_val a w e).symm.trans (h.st_val a z d)))
      obtain rfl : j = k := congrArg Subtype.val eq
      exact h.app_unique r.1 q p
  apply h.room_rel P (by unfold P AddTrace; zf_form)
  · intro i hi
    suffices w : ∃ t, M.E t X ∧ P i t by
      obtain ⟨t,ht,p⟩ := w
      exact ⟨t,ht,p,fun _ _ q => det _ _ _ p q⟩
    let n : BN M := ⟨i,(h.nat_props (a ⊞ b).property).1 _ hi⟩
    rcases h.st_lt_or n a with e|e
    · obtain ⟨t,ht,p,_⟩ := l.1.2 _ e
      exact ⟨_,ht,.inl p⟩
    obtain ⟨j,ej⟩ := h.st_diff e
    have jb : j ≺ b := by
      apply h.st_sle.mp
      apply (h.st_left a).mp
      rw [h.st_succ,ej]
      exact h.st_sle.mpr hi
    obtain ⟨t,ht,p,_⟩ := r.1.2 _ jb
    exact ⟨_,ht,.inr ⟨_,by have w := h.st_trace a j; rw [ej] at w; exact w,p⟩⟩
  · rintro i j v _ _ (p|⟨x,t,p⟩) (q|⟨y,u,q⟩)
    · exact l.2 _ _ _ p q
    · exact (apart _ _ _ p q).elim
    · exact (apart _ _ _ q p).elim
    · obtain rfl := r.2 _ _ _ p q
      let z : BN M := ⟨x,(h.nat_props b.property).1 _ (h.app_mem r.1 p).1⟩
      exact (h.st_val a z t).trans (h.st_val a z u).symm

end
end IU872.ZF.Ops.Model

