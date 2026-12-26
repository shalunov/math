import IU633Sizes
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {K X Y Z F U Q A P g : M.obj}
set_option maxHeartbeats 1900000
set_option maxRecDepth 3500

def back (M : Model.{u}) (g i : M.obj) := pick M.empty (fun x => M.mem (M.ordered x i) g)
theorem backDef {i : Γ → M.obj} (g : M.obj) (h : V C i) :
    V C (fun t => back M g (i t)) := by
  unfold back; apply V.pick (V.const _); fo
theorem recover (e : (model M).emb g X Y) {x i : M.obj} (h : M.mem (M.ordered x i) g) :
    back M g i = x :=
  pick_spec (p:=fun x => M.mem (M.ordered x i) g) h (fun _ hz => e.2 _ _ _ hz h)
theorem back_or (e : (model M).emb g X Y) (i : M.obj) :
    back M g i = M.empty ∨
    M.mem (back M g i) X ∧ M.mem (M.ordered (back M g i) i) g := by
  rcases (pick_iff M.empty (fun x => M.mem (M.ordered x i) g) _).mp rfl with ⟨u,_⟩|⟨u,_⟩
  · obtain ⟨a,b,he,l,_⟩ := (cart_spec (M:=M) _ _ _).mp (e.1.1 _ u)
    exact .inr ⟨by unfold back; rw [(op_inj (M:=M) he).1]; exact l,u⟩
  · exact .inl u

theorem formFn {f : M.obj → M.obj} (d : V (base M) f)
    (map : ∀ x, M.mem x X → M.mem (f x) Y) :
    ∃ g, (model M).fn g X Y ∧ ∀ x, M.mem x X → M.mem (M.ordered x (f x)) g := by
  obtain ⟨g,h⟩ := replace X ((V.root M).ord d)
  have r {x y} (hxy : M.mem (M.ordered x y) g) : y = f x := by
    obtain ⟨i,_,he⟩ := (h _).mp hxy
    obtain ⟨rfl,e⟩ := op_inj (M:=M) he
    exact e
  have v (x) (hx : M.mem x X) := (h _).mpr ⟨x,hx,rfl⟩
  refine ⟨g,⟨?_,fun hb hc => (r hb).trans (r hc).symm,fun x hx => ⟨_,map x hx,v x hx⟩⟩,v⟩
  intro t ht
  obtain ⟨x,hx,rfl⟩ := (h _).mp ht
  exact (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,hx,map x hx⟩

def cap (M : Model.{u}) (K X : M.obj) :=
  pick M.omega (fun a => M.mem a K ∧ embedsOrder M X a ∧
    ∀ b, M.mem b K → embedsOrder M X b → a = b ∨ M.mem a b)
theorem capDef {y : Γ → M.obj} (K : M.obj) (v : V C y) :
    V C (fun t => cap M K (y t)) := by
  unfold cap; apply V.pick (V.const _)
  repeat' first | with_reducible apply embedsDef | fo1
theorem capIn (k : Arithmetic M K) (X : M.obj) : M.mem (cap M K X) K := by
  unfold cap
  generalize hp : (fun a => M.mem a K ∧ embedsOrder M X a ∧
    ∀ b, M.mem b K → embedsOrder M X b → a = b ∨ M.mem a b) = p
  rcases (pick_iff M.omega p _).mp rfl with ⟨h,_⟩|⟨h,_⟩
  · rw [← hp] at h ⊢; exact h.1
  · rw [h]; exact k.infinite

theorem capInto (k : Arithmetic M K) (h : shortSeg M K X) : embedsOrder M X (cap M K X) := by
  obtain ⟨c,hc,ic⟩ := h
  obtain ⟨Z,hz⟩ := sep K (embedsDef (V.const X) (V.root M))
  obtain ⟨a,ha,la⟩ := k.ord.2 Z (fun _ t => ((hz _).mp t).1)
    ⟨c,(hz _).mpr ⟨hc,ic⟩⟩
  let P := fun a => M.mem a K ∧ embedsOrder M X a ∧
    ∀ b, M.mem b K → embedsOrder M X b → a = b ∨ M.mem a b
  have l := (hz _).mp ha
  have u : P a := ⟨l.1,l.2,fun b t i => la _ ((hz _).mpr ⟨t,i⟩)⟩
  have uniq (b) (hb : P b) : b = a := by
    rcases hb.2.2 a l.1 l.2 with e|v
    · exact e
    rcases u.2.2 b hb.1 hb.2.1 with e|w
    · exact e.symm
    · exact ((model M).asym _ _ v w).elim
  change embedsOrder M X (pick M.omega P)
  rw [pick_spec u uniq]; exact l.2

theorem regular (k : Arithmetic M K) (f : (model M).count M.omega F)
    (a : inside M Q K A F) (u : isUnion M F U) (h : (model M).full K U)
    (r : ¬ (model M).omegaCofinal M.omega K) :
    ∃ R B, (model M).full Q R ∧ (model M).full K B ∧ M.sub (cart M R B) A := by
  apply Classical.byContradiction
  intro n
  obtain ⟨d,ed⟩ := count_image (sndDef (V.root M)) f
  have s (B) (hb : M.mem B (tagsOf M F)) : M.sub B K ∧ shortSeg M K B := by
    obtain ⟨R,hr⟩ := (tagsOf_mem a _).mp hb
    obtain ⟨v,b,l⟩ := rect a hr
    exact ⟨b,k.size _ b fun y => n ⟨R,B,v,y,l⟩⟩
  obtain ⟨g,eg,hg⟩ := formFn (X:=M.omega) (Y:=K)
    (capDef K (backDef d (V.root M))) (fun _ _ => capIn k _)
  apply r
  refine ⟨g,eg,fun b hb => ?_⟩
  apply Classical.byContradiction
  intro no
  apply big k h
  rw [← tagsUnion a u]
  apply k.bounded _ b ⟨d,ed⟩ hb
  intro B hB
  obtain ⟨i,hi,ei⟩ := ed.1.2.2 B hB
  have t := hg i hi
  rw [recover ed ei] at t
  have l := capInto k (s B hB).2
  refine ⟨(s B hB).1,extend l ?_⟩
  rcases chain k (capIn k B) hb with e|v|v
  · rw [e]; exact fun _ m => m
  · exact (k.ord.1 _ hb).2 _ v
  · exact (no ⟨_,_,t,v⟩).elim
end IU633FO
