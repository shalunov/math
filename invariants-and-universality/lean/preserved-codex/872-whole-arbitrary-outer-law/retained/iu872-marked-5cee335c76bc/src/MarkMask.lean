import MarkEscape
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {Z K : V}

theorem mark_split (hx : M.E x h.tape) :
    ∃ u v, M.E u h.tape ∧ M.E v h.tape ∧ M.Flattens u v x := by
  obtain ⟨u,v,hu,hv,flat⟩ := h.split_exists (h.tape_sub _ hx)
  have aux (t) (ht : M.E t h.reals) (incl : ∀ i a, M.App t i a → ∃ j, M.App x j a) :
      M.E t h.tape := by
    have bit (i a) (e : M.App t i a) : M.E a M.two := by
      obtain ⟨j,w⟩ := incl i a e
      exact (h.app_mem (h.space_iff.mp hx) w).2
    have f := h.space_iff.mp ht
    apply h.space_iff.mpr
    constructor
    · intro z hz
      obtain ⟨i,a,hi,_,rfl⟩ := f.1 _ hz
      exact ⟨i,a,hi,bit _ _ hz,rfl⟩
    · intro i hi
      obtain ⟨a,_,e,q⟩ := f.2 i hi
      exact ⟨_,bit _ _ e,e,q⟩
  refine ⟨u,v,aux _ hu ?_,aux _ hv ?_,flat⟩
  · intro i a e
    obtain ⟨j,w⟩ := h.twice_any (h.app_mem (h.space_iff.mp hu) e).1
    exact ⟨_,((flat i j w).1 _).mp e⟩
  · intro i a e
    obtain ⟨j,w⟩ := h.twice_any (h.app_mem (h.space_iff.mp hv) e).1
    exact ⟨_,((flat i j w).2 _).mp e⟩

theorem mark_full_meet {p q : V → Prop} (a : h.TapeFull p) (b : h.TapeFull q) :
    h.TapeFull (fun x => p x ∧ q x) := by
  intro k hk
  obtain ⟨O,co,xo⟩ := a _ (h.ind.2 _ hk)
  obtain ⟨U,cu,xu⟩ := b _ (h.ind.2 _ hk)
  obtain ⟨T,ct,ot,ut⟩ := h.cap_pair hk co cu
  exact ⟨T,ct,fun x hx n => ⟨xo _ hx (fun e => n (ot _ e)),xu _ hx (fun e => n (ut _ e))⟩⟩

theorem mark_full_point {p : V → Prop} (a : h.TapeFull p) : ∃ x, M.E x h.tape ∧ p x := by
  let I := M.succ M.zero
  have sg (i) : M.E i I ↔ i = M.zero :=
    ⟨fun e => (h.succ.mp e).resolve_left h.empty,fun e => h.succ.mpr (.inr e)⟩
  have si : M.Sub I M.N := fun i e => (sg _).mp e ▸ h.ind.1
  obtain ⟨P,cp,w⟩ := a _ (h.ind.2 _ h.ind.1)
  obtain ⟨O,co,oe⟩ := h.one_to_square si sg cp
  apply Classical.byContradiction
  intro no
  apply h.full_too_large I (h.space I h.tape) O _ co.2
  intro x hx
  obtain ⟨u,hu,xu,_⟩ := (h.space_iff.mp hx).2 _ ((sg _).mpr rfl)
  exact (oe _).mpr ⟨hx,u,xu,Classical.byContradiction (fun e => no ⟨u,hu,w _ hu e⟩)⟩

/-- Actual oracle evaluation from a pair of marked records over
points with the same joined degree as x. The sources and row indices
of the records may be different, and neither need be the zero row. -/
def MarkPairRead (f H J x m : V) :=
  ∃ y i z j r s t n, Linked (M:=M) f x y ∧ Linked (M:=M) f x z ∧
    M.App H (M.op y i) r ∧ M.App H (M.op z j) s ∧ M.E t h.tape ∧
    M.Flattens r s t ∧ M.App J (M.op t m) n

theorem mark_pair_read_iff (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (q' : h.TaggedRoster W P H)
    (index : h.MarkIndex U J) (zero : ∀ x y, M.App R x y ↔ M.App P (M.op x M.zero) y)
    (xy : M.App R x y) (hm : M.E m h.tape) :
    h.MarkPairRead f H J x m ↔ h.TuringLe m y := by
  have py := (zero _ _).mp xy
  obtain ⟨hx,_,hy,_⟩ := (p.exact_row _ _ _).mp py
  obtain ⟨w,tag⟩ := h.mark_record_exists h.ind.1 hy
  have xw := (q'.at_pair _ _ _).mpr ⟨_,py,tag⟩
  have wy := h.mark_record_same tag
  constructor
  · rintro ⟨u,i,v,j,r,s,t,n,xu,xv,ur,vs,ht,e,c⟩
    have rw' := (h.mark_related d a p q' xw ur xu).2
    have sw := (h.mark_related d a p q' xw vs xv).2
    have tw := h.join_le (h.app_mem q'.ff ur).2 (h.app_mem q'.ff vs).2 ht e rw' sw
    exact h.turing_trans ((index.domain _ _ ht hm).mp ⟨_,c⟩) (h.turing_trans tw wy.1)
  · intro my
    obtain ⟨v,_,xv,_⟩ := a.input.2 _ (a.regular.sub _ hx)
    obtain ⟨t,ht,e⟩ := h.join_tapes tag.2.1 tag.2.1
    have wt := (h.join_proj tag.2.1 tag.2.1 ht e).1
    obtain ⟨n,c⟩ := (index.domain _ _ ht hm).mpr (h.turing_trans my (h.turing_trans wy.2 wt))
    exact ⟨_,_,_,_,_,_,_,_,⟨_,xv,xv⟩,⟨_,xv,xv⟩,xw,xw,ht,e,c⟩

/-- A positive obstruction on one fixed side of the split. Membership
in each bad set is defined by the actual joined mask and program table. -/
def MarkMiss (C b f H J : V) :=
  ∃ A B, (h.TapeLarge A ∨ h.TapeLarge B) ∧
    (∀ x, M.E x A ↔ M.E x C ∧ ∃ u v m, M.E u h.tape ∧ M.E v h.tape ∧
      M.Flattens u v x ∧ M.E m h.tape ∧ M.Flattens b u m ∧ ¬ h.MarkPairRead f H J x m) ∧
    (∀ x, M.E x B ↔ M.E x C ∧ ∃ u v m, M.E u h.tape ∧ M.E v h.tape ∧
      M.Flattens u v x ∧ M.E m h.tape ∧ M.Flattens b v m ∧ ¬ h.MarkPairRead f H J x m)

theorem mark_miss (d : h.Degrees D q L) (a : h.SingleReading D q L b f g W F)
    (p : h.Marked W F P) (q' : h.TaggedRoster W P H)
    (index : h.MarkIndex U J) (zero : ∀ x y, M.App R x y ↔ M.App P (M.op x M.zero) y)
    (obs : h.DiffuseMap b W R) (cw : M.Sub C W) (full : h.TapeFull (fun x => M.E x C)) :
    h.MarkMiss C b f H J := by
  obtain ⟨A,ae⟩ := h.sep C (fun x => ∃ u v m, M.E u h.tape ∧ M.E v h.tape ∧
    M.Flattens u v x ∧ M.E m h.tape ∧ M.Flattens b u m ∧ ¬ h.MarkPairRead f H J x m)
    (by unfold MarkPairRead Linked; zf_form)
  obtain ⟨B,be⟩ := h.sep C (fun x => ∃ u v m, M.E u h.tape ∧ M.E v h.tape ∧
    M.Flattens u v x ∧ M.E m h.tape ∧ M.Flattens b v m ∧ ¬ h.MarkPairRead f H J x m)
    (by unfold MarkPairRead Linked; zf_form)
  refine ⟨A,B,?_,ae,be⟩
  have small (Y) (no : ¬ h.TapeLarge Y) : h.TapeFull (fun x => ¬ M.E x Y) := by
    intro k hk
    apply Classical.byContradiction
    intro w
    apply no
    refine ⟨k,hk,?_⟩
    intro O co
    exact Classical.byContradiction (fun bad => w ⟨O,co,fun x hx xo xy => bad ⟨x,hx,xy,xo⟩⟩)
  apply Classical.byContradiction
  intro no
  obtain ⟨x,hx,xc,na,nb⟩ := h.mark_full_point (h.mark_full_meet full
    (h.mark_full_meet (small A (fun t => no (.inl t))) (small B (fun t => no (.inr t)))))
  obtain ⟨y,_,xy,_⟩ := obs.regular.ff.2 _ (cw _ xc)
  obtain ⟨u,v,hu,hv,uv⟩ := h.mark_split hx
  obtain ⟨m,hm,bm⟩ := h.join_tapes a.base hu
  obtain ⟨l,hl,bl⟩ := h.join_tapes a.base hv
  obtain ⟨t,ht,bt⟩ := h.join_tapes a.base hx
  have left : h.MarkPairRead f H J x m :=
    Classical.byContradiction fun e => na ((ae _).mpr ⟨xc,_,_,_,hu,hv,uv,hm,bm,e⟩)
  have right : h.MarkPairRead f H J x l :=
    Classical.byContradiction fun e => nb ((be _).mpr ⟨xc,_,_,_,hu,hv,uv,hl,bl,e⟩)
  have id : h.SameDegree y y := ⟨h.turing_refl _,h.turing_refl _⟩
  exact h.mark_halves_block a.base hu hv hx ht hm hl uv bt bm bl obs xy id id
    ⟨(h.mark_pair_read_iff d a p q' index zero xy hm).mp left,
     (h.mark_pair_read_iff d a p q' index zero xy hl).mp right⟩

end
end IU872.ZF.Ops.Model
