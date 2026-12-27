import MarkCluster
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 4800000
noncomputable section
open ArrayData
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y z t r u v w s p e : V}

variable {Z K : V}

def MarkRoute (M : Ops V) (T C Z : V) := M.IsFun T C Z ∧
  ∀ x p, M.App T x p → ∃ u, p = M.op (M.op x M.zero) u

/-- A single source fiber supports collisions at arbitrary internal
depth, even after specifying an internal marked child route. The
center and instruction may depend on the route. -/
def MarkCrowded (W R P H J Z K : V) :=
  ∀ C, M.Sub C W → h.TapeFull (fun x => M.E x C) →
    ∃ y A r, M.E y h.tape ∧ ¬ M.Countable A ∧
      (∀ x, M.E x A ↔ M.E x C ∧ M.App R x y) ∧
      (∀ x, M.E x A → ∀ v, (∃ j, M.App P (M.op x j) v) ↔ M.E v h.tape ∧ h.SameDegree y v) ∧
      h.MarkRecord M.zero y r ∧
      ∀ T, MarkRoute M T C Z → ∃ x i s, M.E x A ∧ M.E i M.N ∧ M.App J (M.op r s) i ∧
        ∀ n, M.E n M.N → ∃ B, M.E x B ∧ M.Sub B A ∧ ¬ M.Countable B ∧
          ∀ t, M.E t B → M.Same n x t ∧ M.App H (M.op t M.zero) r ∧
            ∃ u, M.App T t (M.op (M.op t M.zero) u) ∧ M.App H u s ∧
              M.App K (M.op (M.op t M.zero) u) i

theorem mark_crowded_not_thin (bad : h.MarkCrowded W R P H J Z K) : ¬ h.CommonThin W R := by
  rintro ⟨C,cw,full,thin⟩
  obtain ⟨y,A,_,hy,big,ae,_⟩ := bad _ cw full
  obtain ⟨B,c,be⟩ := thin _ hy
  exact big (h.mark_count_sub (fun _ e => (be _).mpr ((ae _).mp e)) c)

/-- The identity transition provides a route even on the empty domain. -/
theorem mark_identity_route (s : h.SingleReading D q L b f g W F)
    (z : h.MarkPairs W f H J Z K) (cw : M.Sub C W) : ∃ T, MarkRoute M T C Z := by
  obtain ⟨G,fg,g⟩ := h.function C W (fun x y => x = y) (by zf_form)
    (fun x hx => ⟨x,cw _ hx,rfl,fun _ _ e => e.symm⟩)
  obtain ⟨A,fa,a⟩ := h.function C M.N (fun _ y => y = M.zero) (by zf_form)
    (fun _ _ => ⟨_,h.ind.1,rfl,fun _ _ e => e⟩)
  obtain ⟨T,ft,t⟩ := h.mark_route z cw fg fa fa (by
    intro x y xy
    obtain ⟨hx,_,rfl⟩ := (g _ _).mp xy
    obtain ⟨u,_,xu,_⟩ := s.input.2 _ (s.regular.sub _ (cw _ hx))
    exact ⟨_,xu,xu⟩)
  refine ⟨T,ft,?_⟩
  intro x p xp
  have hx := (h.app_mem ft xp).1
  have ax := (a _ _).mpr ⟨hx,h.ind.1,rfl⟩
  exact ⟨_,h.app_unique ft xp (t _ _ _ _ ((g _ _).mpr ⟨hx,cw _ hx,rfl⟩) ax ax)⟩

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)
set_option maxHeartbeats 5000000
noncomputable section
open Ops.Model
variable {D q L b f g W F R P A B C X Y H G J U S T : V}
variable {i j k n m l a x y t r u v w s p e : V}

variable {Z K : V}

theorem mark_crowded_iff (d : z.model.Degrees D q L) (s : z.model.SingleReading D q L b f g W F)
    (p : z.model.Marked W F P) (a : z.model.Representative D q L b f g W R)
    (e : ∀ x y, z.ops.App R x y ↔ z.ops.App P (z.ops.op x z.ops.zero) y)
    (q' : z.model.TaggedRoster W P H) (index : z.model.MarkIndex U J)
    (pairs : z.model.MarkPairs W f H J Z K) :
    z.model.MarkCrowded W R P H J Z K ↔ ¬ z.model.CommonThin W R := by
  let h := z.model
  let M := z.ops
  refine ⟨h.mark_crowded_not_thin,?_⟩
  intro bad C cw full
  obtain ⟨y,A,hy,big,ae,ls⟩ := h.mark_fat d s p a bad cw full
  obtain ⟨r,tag⟩ := h.mark_record_exists h.ind.1 hy
  refine ⟨y,A,r,hy,big,ae,ls,tag,?_⟩
  intro T route
  have sub : M.Sub A h.tape := fun _ v => s.regular.sub _ (cw _ ((ae _).mp v).1)
  let pred := fun x i => ∃ t, M.App T x t ∧ M.App K t i
  obtain ⟨G,fg,ge⟩ := h.function A M.N pred (by unfold pred; zf_form) (by
    intro x hx
    obtain ⟨t,ht,xt,un⟩ := route.1.2 _ ((ae _).mp hx).1
    obtain ⟨i,hi,ti,uq⟩ := pairs.ff.2 _ ht
    refine ⟨i,hi,⟨t,xt,ti⟩,?_⟩
    rintro j _ ⟨w,xw,wj⟩
    obtain rfl := un _ xw
    exact uq _ wj)
  obtain ⟨i,B,hi,large,be⟩ := z.mark_big_fiber sub big fg
  have ba : M.Sub B A := fun _ v => ((be _).mp v).1
  have each (x) (hx : E x B) : M.App H (M.op x M.zero) r ∧ ∃ u v,
      M.App T x (M.op (M.op x M.zero) u) ∧ M.App H u v ∧
      M.App K (M.op (M.op x M.zero) u) i ∧ M.App J (M.op r v) i := by
    obtain ⟨xa,xg⟩ := (be _).mp hx
    obtain ⟨_,_,t,xt,ti⟩ := (ge _ _).mp xg
    obtain ⟨u,rfl⟩ := route.2 _ _ xt
    have hx' := (q'.at_pair _ _ _).mpr ⟨y,(e _ _).mp ((ae _).mp xa).2,tag⟩
    have hz := (h.app_mem pairs.ff ti).1
    obtain ⟨v,_,uv,_⟩ := q'.ff.2 _ (h.op_mem.mp (pairs.sub _ hz)).2
    exact ⟨hx',u,v,xt,uv,ti,(pairs.eval _ _ _ _ _ hz hx' uv).mp ti⟩
  obtain ⟨x,hx,c⟩ := z.mark_cluster (fun _ v => sub _ (ba _ v)) large
  obtain ⟨_,_,v,_,_,_,jv⟩ := each x hx
  refine ⟨x,i,v,ba _ hx,hi,jv,?_⟩
  intro n hn
  obtain ⟨Y,unc,ye⟩ := c n hn
  refine ⟨Y,(ye _).mpr ⟨hx,fun _ _ _ => Iff.rfl⟩,fun _ a => ba _ ((ye _).mp a).1,unc,?_⟩
  intro t ht
  obtain ⟨tb,eq⟩ := (ye _).mp ht
  obtain ⟨tr,u,w,tu,uw,ki,jw⟩ := each _ tb
  obtain rfl := (h.mark_index_eq index jv jw).mp rfl
  exact ⟨eq,tr,u,tu,uw,ki⟩

end
end IU872.ZF.ZFAD
