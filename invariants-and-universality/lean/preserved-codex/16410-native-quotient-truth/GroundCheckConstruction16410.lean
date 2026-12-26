import GroundCheckNames16410
import CohenConditions16410

/-! Internal well-founded recursion for the ordinary Cohen check names on
every given transitive ground set. The argument cuts internally definable
failure sets and uses the ground's Foundation and Replacement; no external
well-foundedness, countable transitive model, or quotient ZFC is used. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace IU16410.CohenRealization
open IU11121.Forcing ZFCModel

private def History (V : ZFCModel.{0}) (A D f t : V.obj) : Prop :=
  V.sub D A ∧ V.isTrans D ∧
  (∀ z, V.mem z f → ∃ x y, V.mem x D ∧ z = V.ordered x y) ∧
  (∀ x, V.mem x D → ∃ y, V.atPair f x y ∧ ∀ z, V.atPair f x z → z = y) ∧
  ∀ x y, V.mem x D → V.atPair f x y → ∀ z,
    V.mem z y ↔ ∃ b w, V.mem b x ∧ V.atPair f b w ∧ z = V.ordered w t

private def Value (V : ZFCModel.{0}) (A t x y : V.obj) : Prop :=
  ∃ D f, History V A D f t ∧ V.mem x D ∧ V.atPair f x y

variable {V : ZFCModel.{0}} {A t : V.obj}

private theorem dHistory (V : ZFCModel.{0}) (A D f t : Nat) :
    V.D (fun s => History V (s A) (s D) (s f) (s t)) := by
  unfold History Sets.isTrans
  int16410

private theorem dValue (V : ZFCModel.{0}) (A t x y : Nat) :
    V.D (fun s => Value V (s A) (s t) (s x) (s y)) := by
  unfold Value
  apply D.some
  apply D.some
  exact (dHistory V (A+2) 1 0 (t+2)).both
    ((D.atom V (x+2) 1).both (D.atPair V 0 (x+2) (y+2)))

private theorem replaceD (V : ZFCModel.{0}) (D : V.obj) (e : Nat → V.obj)
    (R : (Nat → V.obj) → Prop) (definable : V.D R)
    (total : ∀ x, V.mem x D → ∃ y, R (push y (push x e)) ∧
      ∀ z, R (push z (push x e)) → z = y) :
    ∃ S, ∀ y, V.mem y S ↔ ∃ x, V.mem x D ∧ R (push y (push x e)) := by
  obtain ⟨φ,hφ⟩ := definable
  obtain ⟨S,hS⟩ := V.laws.replacement φ e D (by
    intro x hx
    obtain ⟨y,hy,u⟩ := total x hx
    exact ⟨y,(hφ _).mpr hy,fun z hz => u z ((hφ _).mp hz)⟩)
  exact ⟨S,fun y => (hS y).trans (exists_congr fun x => and_congr_right fun _ => hφ _)⟩

private theorem history_unique {D E f g x y z : V.obj}
    (hf : History V A D f t) (hg : History V A E g t)
    (hx : V.mem x D) (hx' : V.mem x E) (hy : V.atPair f x y) (hz : V.atPair g x z) : y = z := by
  let params := push E (push f (V.env g))
  have bd : V.D (fun s => V.mem (s 0) (s 1) ∧ ∃ u v,
      V.atPair (s 2) (s 0) u ∧ V.atPair (s 3) (s 0) v ∧ u ≠ v) := by int16410
  obtain ⟨B, hB⟩ := V.cut D params _ bd
  have bspec (a) : V.mem a B ↔ V.mem a D ∧ V.mem a E ∧ ∃ u v,
      V.atPair f a u ∧ V.atPair g a v ∧ u ≠ v := hB a
  by_contra ne
  have xB := (bspec x).mpr ⟨hx,hx',y,z,hy,hz,ne⟩
  obtain ⟨a,ha,low⟩ := V.laws.foundation B (fun h => V.laws.empty_spec _ (h ▸ xB))
  obtain ⟨aD,aE,u,v,fu,gv,uv⟩ := (bspec a).mp ha
  have child {b w w' : V.obj} (hb : V.mem b a) (fw : V.atPair f b w)
      (gw : V.atPair g b w') : w = w' := by
    by_contra d
    exact low b hb ((bspec b).mpr ⟨hf.2.1 a aD _ hb,hg.2.1 a aE _ hb,w,w',fw,gw,d⟩)
  apply uv
  apply V.laws.ext
  intro q
  constructor
  · intro hq
    obtain ⟨b,w,hb,fw,e⟩ := (hf.2.2.2.2 a u aD fu q).mp hq
    obtain ⟨w',gw,_⟩ := hg.2.2.2.1 b (hg.2.1 a aE b hb)
    exact (hg.2.2.2.2 a v aE gv q).mpr ⟨b,w',hb,gw,(child hb fw gw) ▸ e⟩
  · intro hq
    obtain ⟨b,w',hb,gw,e⟩ := (hg.2.2.2.2 a v aE gv q).mp hq
    obtain ⟨w,fw,_⟩ := hf.2.2.2.1 b (hf.2.1 a aD b hb)
    exact (hf.2.2.2.2 a u aD fu q).mpr ⟨b,w,hb,fw,(child hb fw gw).symm ▸ e⟩

private theorem value_unique {x y z : V.obj} (h : Value V A t x y) (g : Value V A t x z) :
    y = z := by
  obtain ⟨D,f,hf,hx,hy⟩ := h
  obtain ⟨E,g,hg,hx',hz⟩ := g
  exact history_unique hf hg hx hx' hy hz

private theorem value_children {x y : V.obj} (h : Value V A t x y) :
    ∀ z, V.mem z y ↔ ∃ b w, V.mem b x ∧ Value V A t b w ∧ z = V.ordered w t := by
  obtain ⟨D,f,hf,hx,hy⟩ := h
  intro z
  constructor
  · intro hz
    obtain ⟨b,w,hb,hw,e⟩ := (hf.2.2.2.2 x y hx hy z).mp hz
    exact ⟨b,w,hb,⟨D,f,hf,hf.2.1 x hx _ hb,hw⟩,e⟩
  · rintro ⟨b,w,hb,hw,e⟩
    have bD := hf.2.1 x hx b hb
    obtain ⟨v,hv,_⟩ := hf.2.2.2.1 b bD
    have wv := value_unique hw ⟨D,f,hf,bD,hv⟩
    exact (hf.2.2.2.2 x y hx hy z).mpr ⟨b,v,hb,hv,wv ▸ e⟩

private theorem value_down {x y b : V.obj} (h : Value V A t x y) (hb : V.mem b x) :
    ∃ w, Value V A t b w := by
  obtain ⟨D,f,hf,hx,hy⟩ := h
  have bD := hf.2.1 x hx b hb
  obtain ⟨w,hw,_⟩ := hf.2.2.2.1 b bD
  exact ⟨w,D,f,hf,bD,hw⟩

private theorem good_history {D : V.obj} (sub : V.sub D A) (dt : V.isTrans D)
    (total : ∀ x, V.mem x D → ∃ y, Value V A t x y) :
    ∃ f R, V.Map f D R ∧ History V A D f t ∧
      ∀ x, V.mem x D → ∀ y, V.atPair f x y ↔ Value V A t x y := by
  let params := push A (V.env t)
  have rel {x y z : V.obj} (h : Value V A t x y) (h' : Value V A t x z) : z = y :=
    value_unique h' h
  obtain ⟨R,hR⟩ := replaceD V D params _ (dValue V 2 3 1 0) (by
    intro x hx
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,hy,fun z hz => rel hy hz⟩)
  obtain ⟨f,hf⟩ := V.relate D R params (fun s => Value V (s 2) (s 3) (s 0) (s 1))
    (dValue V 5 6 0 1)
  have valueRange {x y : V.obj} (hx : V.mem x D) (hy : Value V A t x y) : V.mem y R :=
    (hR y).mpr ⟨x,hx,hy⟩
  have g : V.Map f D R := (hf.map (fun x hx => by
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,valueRange hx hy,hy,fun z _ hz => rel hy hz⟩)).1
  have eq (x) (hx : V.mem x D) (y) : V.atPair f x y ↔ Value V A t x y := by
    refine ⟨fun e => ?_,fun h => (hf.2 x y hx (valueRange hx h)).mpr h⟩
    obtain ⟨u,v,_,vR,ev⟩ := hf.1 _ e
    obtain ⟨eu,ev⟩ := ordered_inj ev
    subst u v
    exact (hf.2 x y hx vR).mp e
  refine ⟨f,R,g,⟨sub,dt,?_,?_,?_⟩,eq⟩
  · intro z hz
    obtain ⟨x,y,hx,_,e⟩ := hf.1 z hz
    exact ⟨x,y,hx,e⟩
  · intro x hx
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,(eq x hx y).mpr hy,fun z hz => rel hy ((eq x hx z).mp hz)⟩
  · intro x y hx fy z
    exact (value_children ((eq x hx y).mp fy) z).trans (exists_congr fun b =>
      exists_congr fun w => and_congr_right fun hb =>
        and_congr_left fun _ => (eq b (dt x hx b hb) w).symm)

private theorem addRow (f x u b v : V.obj) :
    V.atPair (adjoin V f (V.ordered x u)) b v ↔ V.atPair f b v ∨ b = x ∧ v = u := by
  exact (adjoin_iff V f (V.ordered x u) (V.ordered b v)).trans
    (or_congr Iff.rfl ⟨ordered_inj,fun ⟨e,d⟩ => congrArg₂ V.ordered e d⟩)

private theorem extend_history {D f x : V.obj} (h : History V A D f t)
    (hx : V.mem x A) (notD : ¬ V.mem x D) (children : V.sub x D) :
    ∃ E k, History V A E k t ∧ V.mem x E := by
  let params := push f (V.env t)
  have code : V.D (fun s => ∃ v, V.atPair (s 2) (s 1) v ∧ s 0 = V.ordered v (s 3)) := by int16410
  obtain ⟨u,hu⟩ := replaceD V x params _ code (by
    intro b hb
    obtain ⟨v,hv,uq⟩ := h.2.2.2.1 b (children b hb)
    refine ⟨V.ordered v t,⟨v,hv,rfl⟩,?_⟩
    rintro z ⟨w,hw,e⟩
    change z = V.ordered w t at e
    exact e.trans (congrArg (fun v' => V.ordered v' t) (uq w hw)))
  have rows (z : V.obj) : V.mem z u ↔
      ∃ b v, V.mem b x ∧ V.atPair f b v ∧ z = V.ordered v t := by
    exact (hu z).trans ⟨fun ⟨b,hb,v,hv,e⟩ => ⟨b,v,hb,hv,e⟩,fun ⟨b,v,hb,hv,e⟩ => ⟨b,hb,v,hv,e⟩⟩
  let E := adjoin V D x
  let k := adjoin V f (V.ordered x u)
  have domain (z) : V.mem z E ↔ V.mem z D ∨ z = x := adjoin_iff V D x z
  have row (a b) : V.atPair k a b ↔ V.atPair f a b ∨ a = x ∧ b = u := addRow f x u a b
  have atD {a : V.obj} (ha : V.mem a D) (b : V.obj) : V.atPair k a b ↔ V.atPair f a b :=
    (row a b).trans ⟨fun e => e.elim id (fun f => (notD (f.1 ▸ ha)).elim),Or.inl⟩
  have atX (y : V.obj) : V.atPair k x y ↔ y = u := by
    refine (row x y).trans ⟨?_,fun e => .inr ⟨rfl,e⟩⟩
    rintro (e|e)
    · obtain ⟨a,b,ha,eq⟩ := h.2.2.1 _ e
      exact (notD ((ordered_inj eq).1.symm ▸ ha)).elim
    · exact e.2
  refine ⟨E,k,⟨?_,?_,?_,?_,?_⟩,(domain x).mpr (.inr rfl)⟩
  · intro z hz
    rcases (domain z).mp hz with hD|eq
    · exact h.1 z hD
    · exact eq.symm ▸ hx
  · intro z hz w hw
    rcases (domain z).mp hz with hD|eq
    · exact (domain w).mpr (.inl (h.2.1 z hD _ hw))
    · exact (domain w).mpr (.inl (children _ (eq ▸ hw)))
  · intro z hz
    rcases (adjoin_iff V f (V.ordered x u) z).mp hz with hf|eq
    · obtain ⟨a,b,ha,e⟩ := h.2.2.1 z hf
      exact ⟨a,b,(domain a).mpr (.inl ha),e⟩
    · exact ⟨x,u,(domain x).mpr (.inr rfl),eq⟩
  · intro z hz
    rcases (domain z).mp hz with hD|eq
    · obtain ⟨y,hy,uq⟩ := h.2.2.2.1 z hD
      exact ⟨y,(atD hD y).mpr hy,fun w hw => uq w ((atD hD w).mp hw)⟩
    · subst z
      exact ⟨u,(atX u).mpr rfl,fun w hw => (atX w).mp hw⟩
  · intro z v hz hv r
    rcases (domain z).mp hz with hzD|eq
    · exact (h.2.2.2.2 z v hzD ((atD hzD v).mp hv) r).trans <|
        exists_congr fun b => exists_congr fun w => and_congr_right fun hb =>
          and_congr_left fun _ => (atD (h.2.1 z hzD b hb) w).symm
    · subst z
      have vu := (atX v).mp hv
      subst v
      exact (rows r).trans (exists_congr fun b => exists_congr fun w => and_congr_right fun hb =>
        and_congr_left fun _ => (atD (children b hb) w).symm)

private theorem value_total (hA : V.isTrans A) (x : V.obj) (hx : V.mem x A) :
    ∃ y, Value V A t x y := by
  let par := push A (V.env t)
  have gD : V.D (fun s => ∃ y, Value V (s 1) (s 2) (s 0) y) := by
    apply D.some
    exact dValue V 2 3 1 0
  obtain ⟨D,hD⟩ := V.cut A par _ gD
  have gd (z) : V.mem z D ↔ V.mem z A ∧ ∃ y, Value V A t z y := hD z
  obtain ⟨B,hB⟩ := V.cut A par _ gD.neg
  have bd (z) : V.mem z B ↔ V.mem z A ∧ ¬ ∃ y, Value V A t z y := hB z
  by_contra bad
  have xB := (bd x).mpr ⟨hx,bad⟩
  obtain ⟨a,ha,low⟩ := V.laws.foundation B (fun eq => V.laws.empty_spec _ (eq ▸ xB))
  obtain ⟨aA,aBad⟩ := (bd a).mp ha
  have dt : V.isTrans D := by
    intro z hz b hb
    obtain ⟨zA,y,hy⟩ := (gd z).mp hz
    exact (gd b).mpr ⟨hA z zA b hb,value_down hy hb⟩
  obtain ⟨f,R,_,history,_⟩ := good_history
    (fun z hz => ((gd z).mp hz).1) dt (fun z hz => ((gd z).mp hz).2)
  have aNotD : ¬ V.mem a D := fun hd => aBad ((gd a).mp hd).2
  have child : V.sub a D := by
    intro b hb
    have bA := hA a aA b hb
    refine (gd b).mpr ⟨bA,Classical.byContradiction fun bad => low b hb ((bd b).mpr ⟨bA,bad⟩)⟩
  obtain ⟨E,k,hk,he⟩ := extend_history history aA aNotD child
  obtain ⟨y,hy,_⟩ := hk.2.2.2.1 a he
  exact aBad ⟨y,E,k,hk,he,hy⟩

/-- Build the genuine ground check-name recursion chart on an arbitrary
internally transitive set, not merely a supplied isolated finite chart. -/
theorem check_chart_exists (V : ZFCModel.{0}) (A : V.obj) (hA : V.isTrans A) :
    ∃ C : CheckChart V, C.domain = A := by
  obtain ⟨f,R,hf,H,_⟩ := good_history (t := V.empty) (fun _ h => h) hA
    (fun x hx => value_total hA x hx)
  refine ⟨⟨A,R,f,hA,hf,?_⟩,rfl⟩
  intro a ha x p
  constructor
  · intro e
    obtain ⟨b,w,hb,g,eq⟩ := (H.2.2.2.2 a _ ha (hf.2 a ha).2 _).mp e
    obtain ⟨xw,pTop⟩ := ordered_inj eq
    exact ⟨pTop,b,hb,(map_at hf g).trans xw.symm⟩
  · rintro ⟨rfl,b,hb,rfl⟩
    exact (H.2.2.2.2 a _ ha (hf.2 a ha).2 _).mpr
      ⟨b,_,hb,(hf.2 b (hA a ha b hb)).2,rfl⟩

/-- On every transitive ground set the actual check-name chart embeds into
the specified, unchanged generic quotient, preserving and reflecting both
atomic relations and exhausting members below every image element. -/
theorem realized_check_chart (V : ZFCModel.{0}) (A : V.obj) (hA : V.isTrans A)
    {F : GenericFilter V} (g : GenericOnAdd F) :
    ∃ C : CheckChart V, C.domain = A ∧ Function.Injective (checkEmbed C g) ∧
      (∀ a b : {x // V.mem x C.domain},
        g.mem (checkEmbed C g a) (checkEmbed C g b) ↔ V.mem a.val b.val) ∧
      ∀ (b : {x // V.mem x C.domain}) (z : g.Domain),
        g.mem z (checkEmbed C g b) ↔
          ∃ a : {x // V.mem x C.domain}, V.mem a.val b.val ∧ checkEmbed C g a = z := by
  obtain ⟨C,eq⟩ := check_chart_exists V A hA
  obtain ⟨P,hP⟩ := V.poset
  exact ⟨C,eq,checkEmbed_injective hP C g,checkEmbed_mem_iff hP C g,checkEmbed_members C g⟩

end IU16410.CohenRealization

#print axioms IU16410.CohenRealization.check_chart_exists
#print axioms IU16410.CohenRealization.realized_check_chart
