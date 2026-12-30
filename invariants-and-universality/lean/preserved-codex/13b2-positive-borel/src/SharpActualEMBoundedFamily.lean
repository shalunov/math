import SharpActualEMMinima
import SharpActualEMBoundedEmbedding
import SharpActualEMBoundedModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {B θ ℓ A γ D Q f Terms Codes Words Big s : V.obj}

/-- An internal omega sequence of register rows has an exact countable
support. The injection remembers a sequence index and an operand slot. -/
theorem sharp_actual_em_row_union
    (terms : V.Product Codes Words Terms) (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Big)
    (sm : V.Map s Terms (V.power ℓ))
    (read : ∀ c w i, V.mem c Codes → V.mem w Words →
      (V.mem i (V.app s (V.ordered c w)) ↔
        V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i)))
    (fm : V.Map f V.omega Terms) :
    ∃ B, V.sub B ℓ ∧ V.AtMost B V.omega ∧
      ∀ i, V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n)) := by
  obtain ⟨B,r⟩ := V.cut ℓ (push f (V.env s))
    (fun u => ∃ n t X, V.atPair (u 1) n t ∧ V.atPair (u 2) t X ∧ V.mem (u 0) X) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i ℓ ∧ ∃ n t X, V.atPair f n t ∧ V.atPair s t X ∧ V.mem i X at r
  have exactB (i : V.obj) : V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n)) := by
    constructor
    · intro h
      obtain ⟨_,n,t,X,nt,tx,ix⟩ := (r _).mp h
      exact ⟨n,(pair_domain fm nt).1,by rwa [map_at fm nt,map_at sm tx]⟩
    · rintro ⟨n,nw,iX⟩
      have a := fm.2 _ nw
      have b := sm.2 _ a.1
      exact (r _).mpr ⟨(V.laws.power_spec _ _).mp b.1 _ iX,n,_,_,a.2,b.2,iX⟩
  obtain ⟨P,prod⟩ := V.cartesian V.omega V.omega
  obtain ⟨J,q⟩ := V.relate B P (push f (V.env V.empty))
    (fun u => ∃ n k t c w z, u 1 = V.ordered n k ∧ V.atPair (u 2) n t ∧
      t = V.ordered c w ∧ z = V.ordered (u 3) (u 0) ∧ V.atPair w k z) (by int16410)
  change V.Rel B P J (fun i p => ∃ n k t c w z, p = V.ordered n k ∧ V.atPair f n t ∧
    t = V.ordered c w ∧ z = V.ordered V.empty i ∧ V.atPair w k z) at q
  obtain ⟨j,jm,jr⟩ := select q (fun i ib => by
    obtain ⟨n,nw,sn⟩ := (exactB _).mp ib
    obtain ⟨c,w,cc,ww,eq⟩ := (terms _).mp (fm.2 _ nw).1
    rw [eq] at sn
    obtain ⟨_,k,kw,ki⟩ := (read _ _ _ cc ww).mp sn
    exact ⟨_,(prod _).mpr ⟨n,k,nw,kw,rfl⟩,n,k,_,c,w,_,rfl,(fm.2 _ nw).2,eq,rfl,ki⟩)
  have ji : V.InjOn j B := by
    intro a b ab bb eq
    obtain ⟨n,k,_,c,w,_,e,nt,rfl,rfl,ka⟩ := jr _ ab
    obtain ⟨n',k',_,c',w',_,e',nt',rfl,rfl,kb⟩ := jr _ bb
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (e.symm.trans (eq.trans e'))
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) ((map_at fm nt).symm.trans (map_at fm nt'))
    obtain ⟨d,u,_,uw,h⟩ := (terms _).mp (pair_domain fm nt).2
    have wm := (words _).mp ((ordered_inj (M := V) h).2.symm ▸ uw)
    exact (ordered_inj (M := V) ((map_at wm ka).symm.trans (map_at wm kb))).2
  exact ⟨B,fun _ h => ((r _).mp h).1,ZFCModel.trans ⟨j,jm,ji⟩ (V.omega_square prod),exactB⟩

/-- The increasing assignment is an actual internal graph. All of its
slots are labelled strictly before the same selected cap. -/
theorem sharp_actual_em_locate
    (sub : V.sub B ℓ) (ol : V.Ordinal ℓ) (ot : V.Ordinal θ)
    (small : V.AtMost B V.omega) (large : ¬ V.AtMost θ V.omega)
    (dm : V.Map D θ Q) (ord : ∀ i, V.mem i θ → V.Ordinal (V.app D i))
    (high : ∀ i, V.mem i θ → V.mem γ (V.app D i))
    (inc : ∀ i j, V.mem i θ → V.mem j θ → V.mem i j → V.mem (V.app D i) (V.app D j)) :
    ∃ b M, V.mem b θ ∧ V.Map M B (V.app D b) ∧
      (∀ i, V.mem i B → ∃ j, V.mem j b ∧ V.app M i = V.app D j) ∧
      (∀ i, V.mem i B → V.Ordinal (V.app M i)) ∧
      (∀ i, V.mem i B → V.mem γ (V.app M i)) ∧
      (∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app M i) (V.app M j)) := by
  obtain ⟨F,b,bt,fm,_,iso,below⟩ := sharp_em_bounded_embedding sub ol ot small large
  obtain ⟨R,rel⟩ := V.relate B Q (push F (V.env D))
    (fun s => ∃ j, V.atPair (s 2) (s 0) j ∧ V.atPair (s 3) j (s 1)) (by int16410)
  change V.Rel B Q R (fun x y => ∃ j, V.atPair F x j ∧ V.atPair D j y) at rel
  obtain ⟨M,mm,mr⟩ := select rel (fun x xb => ⟨_,(dm.2 _ (fm.2 x xb).1).1,
    _,(fm.2 x xb).2,(dm.2 _ (fm.2 x xb).1).2⟩)
  have read (x : V.obj) (xb : V.mem x B) : V.app M x = V.app D (V.app F x) := by
    obtain ⟨i,xi,iy⟩ := mr x xb
    rw [map_at fm xi,map_at dm iy]
  refine ⟨b,M,bt,⟨mm.1,fun i ib => ⟨?_,(mm.2 _ ib).2⟩⟩,fun i ib => ⟨_,below _ ib,read i ib⟩,
    fun i ib => ?_,fun i ib => ?_,fun i j ib jb ij => ?_⟩
  · rw [read _ ib]
    exact inc _ _ (fm.2 i ib).1 bt (below _ ib)
  · rw [read _ ib]
    exact ord _ (fm.2 _ ib).1
  · rw [read _ ib]
    exact high _ (fm.2 _ ib).1
  · rw [read _ ib,read _ jb]
    exact inc _ _ (fm.2 _ ib).1 (fm.2 _ jb).1 ((iso _ _ ib jb).mp ij)

variable {G : SharpEMDecoder V} {U O Move T Theory : V.obj}

/-- Keep every row in the family, including rows where no output witness
exists. Membership in the stored diagram agrees with both real truth tables. -/
def sharpEMFamily (G : SharpEMDecoder V) (U A O γ B Move T Theory f : V.obj) : Prop :=
  sharpEMBoundedModel G U A O γ B Move T Theory ∧
  ∃ Fixed Key Local Z α Stock E D₀ I S R W H P Plus F E' D' I' S' R' W' Y J,
    SharpEMMount V B Move γ A Fixed Key Local Z α Stock ∧
    SharpEMRealized G U A O γ Z E D₀ I S R W H P Plus T F E' D' I' S' R' W' Y J ∧
    ∀ n, V.mem n V.omega → ∃ c w, V.app f n = V.ordered c w ∧ V.mem c G.C ∧ V.mem w Local ∧
      (V.atPair Theory c w ↔ V.atPair S c (V.app α w)) ∧
      (V.atPair Theory c w ↔ V.atPair S' c (V.app J (V.app α w)))

theorem sharp_actual_em_family_reads
    (big : ∀ z, V.mem z Big ↔ (∃ i, V.mem i ℓ ∧ z = V.ordered V.empty i) ∨
      (∃ x, (V.mem x (V.succ γ) ∨ x = A) ∧ z = V.ordered (V.succ V.empty) x))
    (words : ∀ w, V.mem w Words ↔ V.Map w V.omega Big)
    (terms : V.Product G.C Words Terms)
    (read : ∀ c w i, V.mem c G.C → V.mem w Words →
      (V.mem i (V.app s (V.ordered c w)) ↔
        V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i)))
    (fm : V.Map f V.omega Terms)
    (exactB : ∀ i, V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n)))
    (model : sharpEMBoundedModel G U A O γ B Move T Theory) :
    sharpEMFamily G U A O γ B Move T Theory f := by
  refine ⟨model,?_⟩
  obtain ⟨Fixed,Key,Local,Z,α,Stock,E,D₀,I,S,R,W,H,P,Plus,F,E',D',I',S',R',W',Y,J,
    Rows,_,_,_,_,_,_,mount,q,rows,_,_,_,_,_,_,_,old,new,_⟩ := model
  have allRows := sharp_actual_em_all_supported_rows mount.names mount.key big words mount.words
    terms rows read
  refine ⟨Fixed,Key,Local,Z,α,Stock,E,D₀,I,S,R,W,H,P,Plus,F,E',D',I',S',R',W',Y,J,mount,q,?_⟩
  intro n nw
  obtain ⟨c,w,cc,ww,e⟩ := (rows _).mp
    (allRows _ (fm.2 _ nw).1 (fun i h => (exactB _).mpr ⟨n,nw,h⟩))
  exact ⟨c,w,e,cc,ww,old.2 _ _ cc ww,new.2 _ _ cc ww⟩

/-- The alphabet and support graph are chosen before the family. The
cap and graph of old labels are chosen before the level or its order.
Any transitive level containing that initial segment and A works. -/
theorem sharp_actual_em_bounded_family (G : SharpEMDecoder V)
    (og : V.Ordinal γ) (ag : V.sub A γ) (ol : V.Ordinal ℓ)
    (ot : V.Ordinal θ) (large : ¬ V.AtMost θ V.omega)
    (dm : V.Map D θ Q) (ord : ∀ i, V.mem i θ → V.Ordinal (V.app D i))
    (high : ∀ i, V.mem i θ → V.mem γ (V.app D i))
    (inc : ∀ i j, V.mem i θ → V.mem j θ → V.mem i j → V.mem (V.app D i) (V.app D j)) :
    ∃ Big Words Terms s,
      (∀ z, V.mem z Big ↔ (∃ i, V.mem i ℓ ∧ z = V.ordered V.empty i) ∨
        (∃ x, (V.mem x (V.succ γ) ∨ x = A) ∧ z = V.ordered (V.succ V.empty) x)) ∧
      (∀ w, V.mem w Words ↔ V.Map w V.omega Big) ∧
      V.Product G.C Words Terms ∧ V.Map s Terms (V.power ℓ) ∧
      (∀ t, V.mem t Terms → V.AtMost (V.app s t) V.omega) ∧
      (∀ c w i, V.mem c G.C → V.mem w Words →
        (V.mem i (V.app s (V.ordered c w)) ↔
          V.mem i ℓ ∧ ∃ n, V.mem n V.omega ∧ V.atPair w n (V.ordered V.empty i))) ∧
      ∀ f, V.Map f V.omega Terms →
        ∃ B b M, V.sub B ℓ ∧ V.AtMost B V.omega ∧
          (∀ i, V.mem i B ↔ ∃ n, V.mem n V.omega ∧ V.mem i (V.app s (V.app f n))) ∧
          V.mem b θ ∧ V.Map M B (V.app D b) ∧
          (∀ i, V.mem i B → ∃ j, V.mem j b ∧ V.app M i = V.app D j) ∧
          (∀ i j, V.mem i B → V.mem j B → V.mem i j → V.mem (V.app M i) (V.app M j)) ∧
          ∀ U, V.isTrans U → V.sub (V.app D b) U → V.mem A U →
            (∃ O, sharpEMMinima V U O) ∧
            ∀ O, sharpEMMinima V U O →
              ∃ T Theory, V.isTrans T ∧ V.mem A T ∧ V.mem γ T ∧
                sharpEMFamily G U A O γ B M T Theory f := by
  obtain ⟨_,Big,names,key⟩ := sharp_actual_em_alphabet V ℓ (V.succ γ) A
  have big (z : V.obj) : V.mem z Big ↔ (∃ i, V.mem i ℓ ∧ z = V.ordered V.empty i) ∨
      (∃ x, (V.mem x (V.succ γ) ∨ x = A) ∧ z = V.ordered (V.succ V.empty) x) :=
    (key _).trans (or_congr Iff.rfl (exists_congr fun x => and_congr (names x) Iff.rfl))
  obtain ⟨Words,words⟩ := V.map_space V.omega Big
  obtain ⟨Terms,terms⟩ := V.cartesian G.C Words
  obtain ⟨s,sm,each,read⟩ := sharp_actual_em_row_support_graph (ℓ := ℓ) terms words
  refine ⟨Big,Words,Terms,s,big,words,terms,sm,each,read,?_⟩
  intro f fm
  obtain ⟨B,sub,small,exactB⟩ := sharp_actual_em_row_union terms words sm read fm
  obtain ⟨b,M,bt,mm,old,mo,mh,mi⟩ := sharp_actual_em_locate sub ol ot small large dm ord high inc
  refine ⟨B,b,M,sub,small,exactB,bt,mm,old,mi,?_⟩
  intro U tr du au
  refine ⟨sharp_actual_em_minima V U,?_⟩
  intro O wo
  obtain ⟨T,Theory,tt,gt,at',model⟩ :=
    sharp_actual_em_bounded_model G tr wo og ag (du _ (high b bt)) au
      (show V.Map M B U from ⟨mm.1,fun i ib => ⟨du _ (mm.2 _ ib).1,(mm.2 _ ib).2⟩⟩) mo mh mi
  exact ⟨T,Theory,tt,at',gt,sharp_actual_em_family_reads big words terms read fm exactB model⟩

end IU13B2.Dyadic.InternalTree.Loom
