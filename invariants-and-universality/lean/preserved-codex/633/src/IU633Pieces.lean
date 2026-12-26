import IU633Regular
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K F U Q A P d e g : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500

def piece (M : Model.{u}) (d e : M.obj) (z : N M) :=
  cutSet M (back M d (lo z).v) (fun t => M.mem t (back M e (hi z).v))
theorem piece_mem (d e : M.obj) (z : N M) (t : M.obj) :
    M.mem t (piece M d e z) ↔
    M.mem t (back M d (lo z).v) ∧ M.mem t (back M e (hi z).v) :=
  cut_mem _ ((V.root M).mem (V.const _)) _
theorem pieceDef {i : Γ → N M} (d e : M.obj) (h : Num C i) :
    V C (fun t => piece M d e (i t)) :=
  cutDef (p:=fun t x => M.mem x (back M e (hi (i t)).v))
    (backDef d h.lo.v) ((V.last _).mem (backDef e h.hi.v.up.up))
theorem finiteBounds (k : Arithmetic M K) (p : (model M).partition M.omega K P)
    (ed : (model M).emb d P M.omega) (n : N M) :
    ∃ b, M.mem b K ∧ ∀ i : N M, i ≤ n → M.sub (back M d i.v) b := by
  have single (i : N M) : ∃ b, M.mem b K ∧ M.sub (back M d i.v) b := by
    rcases back_or ed i.v with h|h
    · rw [h]; exact ⟨_,k.infinite,fun _ t => (M.empty_spec _ t).elim⟩
    exact (p.2.1 _ h.1).2.1
  apply D.ind (r:=fun l => ∃ b, M.mem b K ∧ ∀ i : N M, i ≤ l → M.sub (back M d i.v) b) _ _ _ n
  · unfold IU16410.Sets.sub
    repeat' first | with_reducible apply backDef | fo1
  · obtain ⟨b,hb,t⟩ := single 0
    exact ⟨b,hb,fun i u => by rw [anti u (zle _)]; exact t⟩
  · rintro l ⟨b,hb,t⟩
    obtain ⟨c,hc,h⟩ := single (S l)
    obtain ⟨z,hz,bc,cc⟩ := bigger k hb hc
    refine ⟨z,hz,fun i hi x hx => ?_⟩
    rcases hi with rfl|u
    · exact cc _ (h x hx)
    · exact bc _ (t i (ltS.mp u) _ hx)

structure Cover (M : Model.{u}) (Q K A F U P d e g : M.obj) : Prop where
  card : Arithmetic M K
  fam : inside M Q K A F
  union : isUnion M F U
  full : (model M).full K U
  part : (model M).partition M.omega K P
  index : (model M).emb d P M.omega
  tags : (model M).emb e (tagsOf M F) M.omega
  seq : (model M).fn g M.omega K
  cofinal : ∀ a, M.mem a K → ∃ i b, M.mem (M.ordered i b) g ∧ M.mem a b

def GoodPair (d e g : M.obj) (n j z : N M) :=
  j < lo z ∧ ¬ embedsOrder M (piece M d e z) (read M g n.v)

namespace Cover
variable (c : Cover M Q K A F U P d e g)
include c

theorem hit {z : N M} {t} (h : M.mem t (piece M d e z)) :
    M.mem (back M d (lo z).v) P ∧ M.mem (M.ordered (back M d (lo z).v) (lo z).v) d ∧
    M.mem (back M e (hi z).v) (tagsOf M F) := by
  obtain ⟨l,r⟩ := (piece_mem d e z t).mp h
  rcases back_or c.index (lo z).v with a|a
  · rw [a] at l; exact (M.empty_spec _ l).elim
  rcases back_or c.tags (hi z).v with b|b
  · rw [b] at r; exact (M.empty_spec _ r).elim
  exact ⟨a.1,a.2,b.1⟩

theorem sub (z : N M) : M.sub (piece M d e z) K :=
  fun _ h => (c.part.2.1 _ (c.hit h).1).1 _ ((piece_mem _ _ _ _).mp h).1

theorem large (n j : N M) : ∃ z, GoodPair d e g n j z := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨b,hb,t⟩ := finiteBounds c.card c.part c.index j
  obtain ⟨u,hu,l,r⟩ := bigger c.card hb (read_mem (M:=M) c.seq n.ok).1
  let f := fun x => piece M d e (asN M x)
  have df : V (base M) f := pieceDef _ _ (Num.norm (V.root _))
  let J := img M M.omega f
  have jc : (model M).count M.omega J :=
    count_image df (incl (M:=M) (X:=M.omega) (Y:=M.omega) fun _ x => x)
  have jmem (X) : M.mem X J ↔ ∃ z, X = piece M d e z := by
    rw [show J = img M M.omega f from rfl,img_mem _ df]
    constructor
    · rintro ⟨x,_,rfl⟩; exact ⟨_,rfl⟩
    · rintro ⟨z,rfl⟩; exact ⟨_,z.ok,by unfold f; rw [asN_v]⟩
  have eq : M.sUnion J = U := by
    apply M.ext
    intro x
    rw [M.union_spec]
    constructor
    · rintro ⟨X,hx,xt⟩
      obtain ⟨z,rfl⟩ := (jmem _).mp hx
      obtain ⟨R,hR⟩ := (tagsOf_mem c.fam _).mp (c.hit xt).2.2
      exact (c.union x).mpr ⟨_,_,hR,((piece_mem _ _ z x).mp xt).2⟩
    · intro hx
      obtain ⟨I,hI,xI,_⟩ := c.part.2.2 x (c.full.1 x hx)
      obtain ⟨R,B,hB,xB⟩ := (c.union x).mp hx
      obtain ⟨i,hi,di⟩ := c.index.1.2.2 _ hI
      obtain ⟨a,ha,ea⟩ := c.tags.1.2.2 _ ((tagsOf_mem c.fam _).mpr ⟨_,hB⟩)
      let z := cp (M:=M) ⟨i,hi⟩ ⟨a,ha⟩
      refine ⟨_,(jmem _).mpr ⟨z,rfl⟩,(piece_mem _ _ z _).mpr ?_⟩
      simp only [z,lo_cp,hi_cp,recover c.index di,recover c.tags ea]
      exact ⟨xI,xB⟩
  apply big c.card c.full
  rw [← eq]
  apply c.card.bounded J u jc hu
  intro X hx
  obtain ⟨z,rfl⟩ := (jmem _).mp hx
  refine ⟨c.sub z,?_⟩
  rcases total (lo z) j with a|a
  · exact identityOrder fun x hx => l _ (t _ a _ ((piece_mem _ _ z _).mp hx).1)
  · apply extend _ r
    exact Classical.byContradiction fun v => bad ⟨z,a,v⟩

end Cover
end IU633FO
