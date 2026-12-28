import RelayLeastClosedNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU13B1.Large
open IU13B2.Dyadic.InternalTree.SyntaxAll

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private theorem middle_project_exists {n Y B D i : V.obj} (code : codes V n Y B) :
    ∃ P, IU13B1.Large.project V n Y D i P := by
  have form : Uniform (fun M s => ∃ t, M.mem t (s 3) ∧ column M (s 1) (s 2) (s 0) t (s 4)) := by
    repeat first | apply column_form | apply memF | apply con | apply exF
  obtain ⟨φ,φ₀⟩ := form
  obtain ⟨P,p⟩ := V.cut B (push n (push Y (push D (V.env i)))) _ ⟨φ,φ₀ V⟩
  refine ⟨P,fun s => (p s).trans ?_⟩
  change (V.mem s B ∧ ∃ t, V.mem t D ∧ column V n Y s t i) ↔ _
  exact ⟨And.right,by
    rintro ⟨t,td,col⟩
    exact ⟨(code _).mpr col.1,t,td,col⟩⟩

/-- Compose the two actual least simultaneous relation algebras
through an internally coded middle relation, rather than replacing
the original Elementary definition by external formulas. -/
theorem least_closed_factors
    {n X Y Z A B C D E : V.obj}
    (ca : codes V n X A) (cb : codes V n Y B) (cc : codes V n Z C)
    (least : ∀ H, Closed V n X Z A C H → V.atPair H D E) :
    ∃ F, (∀ H, Closed V n X Y A B H → V.atPair H D F) ∧
      (∀ H, Closed V n Y Z B C H → V.atPair H F E) := by
  obtain ⟨L,lc,lr⟩ := actual_least_closed_family ca cb
  obtain ⟨R,rc,rr⟩ := actual_least_closed_family cb cc
  obtain ⟨LA,lap⟩ := V.cartesian (V.power A) (V.power B)
  obtain ⟨RA,rap⟩ := V.cartesian (V.power B) (V.power C)
  have ll := full_product_is_closed ca cb lap
  have rl := full_product_is_closed cb cc rap
  obtain ⟨P,p⟩ := V.cartesian (V.power A) (V.power C)
  obtain ⟨H,h⟩ := V.cut P (push L (V.env R))
    (fun q => ∃ D F E, q 0 = V.ordered D E ∧ V.atPair (q 1) D F ∧ V.atPair (q 2) F E) (by sets16410)
  change ∀ w, V.mem w H ↔ V.mem w P ∧ ∃ D F E, w = V.ordered D E ∧ V.atPair L D F ∧ V.atPair R F E at h
  have hc D E : V.atPair H D E ↔ ∃ F, V.atPair L D F ∧ V.atPair R F E := by
    change V.mem (V.ordered D E) H ↔ _
    constructor
    · intro de
      obtain ⟨_,D',F,E',eq,dl,er⟩ := (h _).mp de
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨F,dl,er⟩
    · rintro ⟨F,dl,er⟩
      have dp := (lr _ _).mp dl _ ll
      have ep := (rr _ _).mp er _ rl
      obtain ⟨D',F',da,fb,eq⟩ := (lap _).mp dp
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨F',E',_,ec,eq⟩ := (rap _).mp ep
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact (h _).mpr ⟨(p _).mpr ⟨D,E,da,ec,rfl⟩,D,F,E,rfl,dl,er⟩
  have hl : Closed V n X Z A C H := by
    constructor
    · intro i j ni nj D E atoms
      rcases atoms with ⟨a,c⟩|⟨a,c⟩
      · obtain ⟨F,m⟩ := Emb.atom_set cb ni nj True
        exact (hc _ _).mpr ⟨F,lc.atoms _ _ ni nj _ _ (.inl ⟨a,m⟩),
          rc.atoms _ _ ni nj _ _ (.inl ⟨m,c⟩)⟩
      · obtain ⟨F,m⟩ := Emb.atom_set cb ni nj False
        exact (hc _ _).mpr ⟨F,lc.atoms _ _ ni nj _ _ (.inr ⟨a,m⟩),
          rc.atoms _ _ ni nj _ _ (.inr ⟨m,c⟩)⟩
    · intro D E de P Q mp mq
      obtain ⟨F,df,fe⟩ := (hc _ _).mp de
      obtain ⟨T,t⟩ := V.cut B (V.env F) (fun q => ¬V.mem (q 0) (q 1)) (by sets16410)
      have mt : minus V B F T := t
      exact (hc _ _).mpr ⟨T,lc.neg _ _ df _ _ mp mt,rc.neg _ _ fe _ _ mt mq⟩
    · intro D E P Q de pq L' R' ml mr
      obtain ⟨F,df,fe⟩ := (hc _ _).mp de
      obtain ⟨G,pg,gq⟩ := (hc _ _).mp pq
      obtain ⟨T,t⟩ := V.cut F (V.env G) (fun q => V.mem (q 0) (q 1)) (by sets16410)
      have mt : meet V F G T := t
      exact (hc _ _).mpr ⟨T,lc.conj _ _ _ _ df pg _ _ ml mt,rc.conj _ _ _ _ fe gq _ _ mt mr⟩
    · intro i ni D E de P Q lp rp
      obtain ⟨F,df,fe⟩ := (hc _ _).mp de
      obtain ⟨T,mt⟩ := middle_project_exists (i := i) (D := F) cb
      exact (hc _ _).mpr ⟨T,lc.some _ ni _ _ df _ _ lp mt,rc.some _ ni _ _ fe _ _ mt rp⟩
  obtain ⟨F,dl,er⟩ := (hc _ _).mp (least H hl)
  exact ⟨F,(lr _ _).mp dl,(rr _ _).mp er⟩

/-- Compose actual internal elementary maps between the same model's
set-sized interpreted ranks. No external finite-arity simplification
is used in the composition of the original relation semantics. -/
theorem actual_elementary_composition
    {X Y Z j k : V.obj} (e : Elementary V X Y j) (f : Elementary V Y Z k) :
    ∃ c, Elementary V X Z c ∧ ∀ a, V.mem a X → V.app c a = V.app k (V.app j a) := by
  obtain ⟨P,p⟩ := V.cartesian X Z
  obtain ⟨c,cm,_,rel⟩ := internal_compose_graph e.1 f.1 p
  have comp a (ax : V.mem a X) :
      V.app c a = V.app k (V.app j a) :=
    map_at cm ((rel _ _).mpr ⟨_,(e.1.2 _ ax).2,(f.1.2 _ (e.1.2 _ ax).1).2⟩)
  refine ⟨c,⟨cm,?_ ,?_⟩,comp⟩
  · intro a b ax bx eq
    rw [comp _ ax,comp _ bx] at eq
    exact e.2.1 _ _ ax bx (f.2.1 _ _ (e.1.2 _ ax).1 (e.1.2 _ bx).1 eq)
  · intro n nn A C ca cc D E least s t sA tC matchVals
    obtain ⟨B,cb⟩ := V.map_space n Y
    obtain ⟨F,lf,rf⟩ := least_closed_factors ca cb cc least
    have sm := (ca _).mp sA
    obtain ⟨Q,q⟩ := V.relate n Y (push s (V.env j))
      (fun z => ∃ x, V.atPair (z 2) (z 0) x ∧ V.atPair (z 3) x (z 1)) (by sets16410)
    change V.Rel n Y Q (fun a b => ∃ x, V.atPair s a x ∧ V.atPair j x b) at q
    obtain ⟨w,wm,wr⟩ := select q (by
      intro a an
      have v := sm.2 _ an
      have image := e.1.2 _ v.1
      exact ⟨_,image.1,_,v.2,image.2⟩)
    have sw a (an : V.mem a n) : V.app w a = V.app j (V.app s a) := by
      obtain ⟨x,sx,jx⟩ := wr _ an
      exact (map_at e.1 jx).symm.trans (congrArg (V.app j) (map_at sm sx).symm)
    have wB := (cb _).mpr wm
    have wt a (an : V.mem a n) : V.app t a = V.app k (V.app w a) := by
      rw [sw _ an,← comp _ (sm.2 _ an).1]
      exact matchVals _ an
    exact (e.2.2 _ nn _ _ ca cb _ _ lf _ _ sA wB sw).trans
      (f.2.2 _ nn _ _ cb cc _ _ rf _ _ wB tC wt)

end IU13B2.Dyadic.InternalTree.Loom
