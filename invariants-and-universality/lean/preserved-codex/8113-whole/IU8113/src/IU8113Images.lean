import IU222InternalLaw
import IU882ConeLaw

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000

/- An internal Cantor real is a subset of the model's omega. Each
   cylinder is specified by distinct bit positions, with price 2^-length.
   The internal prefix packing W is the Budget of IU222Cost. -/
def Fair (P : Real M → Prop) : Prop :=
  ∀ k : N M, ∃ A L W T X, IU222FO.Budget M A L W k ∧
    (∀ j : N M, M.mem j.v A → ∀ t u, t < val M L j → u < val M L j →
      val M T (cp j t) = val M T (cp j u) → t = u) ∧
    ∀ r : Real M, ¬ P r →
      ∃ j : N M, M.mem j.v A ∧ ∀ t, t < val M L j →
        bit r (val M T (cp j t)) = bit (IU222FO.row M X j.v) t

variable {P Q : Real M → Prop}

open IU222FO in
theorem fair_iff (P : Real M → Prop) :
    Fair P ↔ Typical M (single M M.empty) (fun g => P (IU222FO.row M g M.empty)) := by
  constructor
  · intro h k
    obtain ⟨A,L,W,T,X,b,i,e⟩ := h k
    obtain ⟨U,u⟩ := seq_exists M (f:=fun _ => M.empty) (V.const _)
    refine ⟨A,L,W,U,T,X,b,fun j hj => ⟨fun t _ => single_mem.mpr (u _),
      fun t l ht hl _ => i j hj t l ht hl⟩,?_⟩
    intro g _ p
    obtain ⟨j,hj,h⟩ := e _ p
    refine ⟨j,hj,fun t ht => ?_⟩
    rw [u]
    exact h t ht
  · intro h k
    obtain ⟨A,L,W,U,T,X,b,i,e⟩ := h k
    have at0 (j : N M) (hj : M.mem j.v A) (t) (ht : t < val M L j) :
        read M U (cp j t).v = M.empty := single_mem.mp ((i j hj).1 t ht)
    refine ⟨A,L,W,T,X,b,fun j hj t l ht hl =>
      (i j hj).2 t l ht hl ((at0 j hj t ht).trans (at0 j hj l hl).symm),?_⟩
    intro r hr
    have er := row_rowsOf (RV.const r) ((single_mem (i:=M.empty)).mpr rfl)
    obtain ⟨j,hj,h⟩ := e _ (rows_rowsOf (RV.const r)) (by dsimp only; rwa [er])
    refine ⟨j,hj,fun t ht => ?_⟩
    have a := h t ht
    rw [at0 j hj t ht,er] at a
    exact a

theorem Fair.mono (h : Fair P) (u : ∀ r, P r → Q r) : Fair Q :=
  (fair_iff _).mpr (IU222FO.Typical.imp ((fair_iff _).mp h) (fun _ _ => u _))

theorem Fair.inter (h : Fair P) (u : Fair Q) : Fair (fun r => P r ∧ Q r) :=
  (fair_iff _).mpr (IU222FO.typical_pair ((fair_iff _).mp h) ((fair_iff _).mp u))

theorem Fair.point (h : Fair P) : ∃ r, P r := by
  apply byContradiction
  intro n
  apply IU222FO.full_product (IU222FO.finite_countable (IU222FO.single_fin M M.empty))
  exact IU222FO.Null.subset ((fair_iff _).mp h) (fun _ _ _ t => n ⟨_,t⟩)

theorem blank_le (x : Real M) : TLe (blank M) x := by
  apply (Computes.kon 0).cong
  intro i
  exact (ite_eq_right (M.empty_spec i.v)).symm

theorem prefix_eq {a : Real M} (ha : TLe a (blank M)) (r : Real M) :
    degree (join a r) = degree r :=
  (degree_eq _ _).mpr ⟨join_le (ha.trans (blank_le r)) (TLe.refl _),join_r _ _⟩

def CoinLaw (M : Model.{u}) (L : M.obj) :=
  ∀ A, M.mem A L ↔ M.sub A (Deg M) ∧ Fair (fun r : Real M => M.mem (degree r) A)

theorem coin_law (M : Model.{u}) : ∃ L, CoinLaw M L := by
  have d : D (base M) (fun A => Fair (fun r : Real M => M.mem (degree r) A)) := by
    apply D.congr _ (fun _ => (fair_iff _).symm)
    apply IU222FO.d_typical (R:=fun A g => M.mem (degree (IU222FO.row M g M.empty)) A)
      (V.const _)
    exact (V.degree (RV.view ((V.last _).rd (V.const _)))).mem (V.root M).up
  obtain ⟨L,e⟩ := sep (M.power (Deg M)) d
  exact ⟨L,fun A => by rw [e,M.power_spec]⟩

theorem coin_prefix {L : M.obj} (l : CoinLaw M L) {a : Real M} (ha : TLe a (blank M))
    (A : M.obj) (s : M.sub A (Deg M)) :
    M.mem A L ↔ Fair (fun r : Real M => M.mem (degree (join a r)) A) := by
  simp only [prefix_eq ha,l A,and_iff_right s]

variable {F : M.obj}

def Above (M : Model.{u}) (c d : M.obj) : Prop :=
  ∃ a b : Real M, c = degree a ∧ d = degree b ∧ TLe a b

theorem above_iff (a b : Real M) : Above M (degree a) (degree b) ↔ TLe a b := by
  constructor
  · rintro ⟨x,y,h,k,l⟩
    exact ((degree_eq _ _).mp h).1.trans (l.trans ((degree_eq _ _).mp k).2)
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

def coneImage (M : Model.{u}) (F c : M.obj) : M.obj :=
  collect M fun e => ∃ d, M.mem d (Deg M) ∧ Above M c d ∧ e = read M F d

theorem image_spec (hf : Maps M (Deg M) (Deg M) F) (c e : M.obj) :
    M.mem e (coneImage M F c) ↔
      ∃ d, M.mem d (Deg M) ∧ Above M c d ∧ e = read M F d := by
  apply collect_spec
  have p : D (base M) (fun t =>
      ∃ d, M.mem d (Deg M) ∧ Above M c d ∧ t = read M F d) := by
    unfold Above
    apply D.ex
    apply D.and ((V.last _).mem (V.const _))
    apply D.and
    · apply D.exR
      apply D.exR
      iq
    · exact (V.root M).up.eq ((V.const _).rd (V.last _))
  obtain ⟨B,b⟩ := sep (Deg M) p
  refine ⟨B,fun t => (b t).trans ⟨And.right,fun v => ⟨?_,v⟩⟩⟩
  obtain ⟨d,h,_,rfl⟩ := v
  exact hf.2 d h

theorem image_sub (hf : Maps M (Deg M) (Deg M) F) (c : M.obj) :
    M.sub (coneImage M F c) (Deg M) := by
  intro e he
  obtain ⟨d,h,_,rfl⟩ := (image_spec hf c e).mp he
  exact hf.2 d h

theorem on_cone (hf : Maps M (Deg M) (Deg M) F) (a b : Real M) (t : TLe a b) :
    M.mem (read M F (degree b)) (coneImage M F (degree a)) :=
  (image_spec hf _ _).mpr ⟨_,(deg_spec _).mpr ⟨b,rfl⟩,(above_iff _ _).mpr t,rfl⟩

theorem image_real (hf : Maps M (Deg M) (Deg M) F) (a : Real M) (e : M.obj) :
    M.mem e (coneImage M F (degree a)) ↔
      ∃ x : Real M, TLe a x ∧ e = read M F (degree x) := by
  constructor
  · intro h
    obtain ⟨d,g,r,s⟩ := (image_spec hf _ _).mp h
    obtain ⟨x,rfl⟩ := (deg_spec _).mp g
    exact ⟨x,(above_iff _ _).mp r,s⟩
  · rintro ⟨x,h,rfl⟩
    exact on_cone hf a x h

theorem member_degree {d : M.obj} (h : M.mem d (Deg M)) (r : Real M) :
    M.mem r.v d ↔ degree r = d := by
  obtain ⟨x,rfl⟩ := (deg_spec _).mp h
  rw [degree_spec x,degree_eq]
  constructor
  · rintro ⟨y,e,a,b⟩
    have k : r = y := Real.ext e
    exact k.symm ▸ And.intro b a
  · exact fun ⟨a,b⟩ => ⟨r,rfl,b,a⟩

theorem union_iff (hf : Maps M (Deg M) (Deg M) F) (c : M.obj) (r : Real M) :
    M.mem r.v (M.sUnion (coneImage M F c)) ↔ M.mem (degree r) (coneImage M F c) := by
  rw [M.union_spec]
  constructor
  · rintro ⟨d,h,s⟩
    rw [(member_degree (image_sub hf c d h) r).mp s]
    exact h
  · exact fun s => ⟨_,s,(degree_spec r _).mpr ⟨r,rfl,TLe.refl _,TLe.refl _⟩⟩

/-- Clause (1), tested on every internal subset, with both quantifiers
expanded. Below we also identify it with equality of actual internal sets. -/
def PushCoin (M : Model.{u}) (F : M.obj) : Prop :=
  ∀ A, M.sub A (Deg M) →
    ((∃ b : Real M, ∀ x, TLe b x → M.mem (read M F (degree x)) A) ↔
      Fair (fun r : Real M => M.mem (degree r) A))

/-- Clause (2), the internal set union of the actual image of each cone. -/
def FullImages (M : Model.{u}) (F : M.obj) : Prop :=
  ∀ c, M.mem c (Deg M) → Fair (fun r : Real M => M.mem r.v (M.sUnion (coneImage M F c)))

theorem decision (ad : AD M) {p : M.obj → Prop} (d : D (base M) p) :
    (∃ b : Real M, ∀ x, TLe b x → p (degree x)) ∨
    (∃ b : Real M, ∀ x, TLe b x → ¬ p (degree x)) := by
  obtain ⟨U,u,m⟩ := martins_law ad
  rcases u.decide d with ⟨A,a,e⟩|⟨A,a,e⟩
  · obtain ⟨b,g⟩ := (m A (u.sub a)).mp a
    exact .inl ⟨b,fun x t => e _ (g _ t)⟩
  · obtain ⟨b,g⟩ := (m A (u.sub a)).mp a
    exact .inr ⟨b,fun x t => e _ (g _ t)⟩

theorem push_to_images (hf : Maps M (Deg M) (Deg M) F)
    (h : PushCoin M F) : FullImages M F := by
  intro c hc
  obtain ⟨a,rfl⟩ := (deg_spec _).mp hc
  have e := (h _ (image_sub hf (degree a))).mp ⟨a,on_cone hf a⟩
  exact e.mono fun r => (union_iff hf _ r).mpr

theorem full_on_base (hf : Maps M (Deg M) (Deg M) F)
    (h : FullImages M F) (a : Real M) :
    Fair (fun r : Real M => ∃ x, TLe a x ∧ degree r = read M F (degree x)) :=
  (h _ ((deg_spec _).mpr ⟨a,rfl⟩)).mono fun _ v =>
    (image_real hf a _).mp ((union_iff hf _ _).mp v)

theorem images_to_push (ad : AD M) (hf : Maps M (Deg M) (Deg M) F)
    (h : FullImages M F) : PushCoin M F := by
  intro A _
  constructor
  · rintro ⟨b,k⟩
    apply (full_on_base hf h b).mono
    rintro r ⟨x,t,e⟩
    rw [e]
    exact k _ t
  · intro e
    rcases decision ad (((V.const F).rd (V.root M)).mem (V.const A)) with a|⟨b,k⟩
    · exact a
    obtain ⟨r,⟨x,t,g⟩,z⟩ := ((full_on_base hf h b).inter e).point
    exact (k x t (g ▸ z)).elim

theorem push_iff_images (ad : AD M) (hf : Maps M (Deg M) (Deg M) F) :
    PushCoin M F ↔ FullImages M F :=
  ⟨push_to_images hf,images_to_push ad hf⟩

def PushLaw (M : Model.{u}) (F U V : M.obj) :=
  ∀ A, M.sub A (Deg M) → (M.mem A V ↔ M.mem (inv M (Deg M) F A) U)

theorem push_eval {U V : M.obj} (m : Martin M U) (v : PushLaw M F U V)
    (A : M.obj) (s : M.sub A (Deg M)) :
    M.mem A V ↔ ∃ b : Real M, ∀ x, TLe b x → M.mem (read M F (degree x)) A := by
  rw [v A s,m _ (inv_sub _ _ _)]
  constructor
  · rintro ⟨b,e⟩
    exact ⟨b,fun x t => ((inv_spec _ _ _ _).mp (e x t)).2⟩
  · rintro ⟨b,e⟩
    exact ⟨b,fun x t => (inv_spec _ _ _ _).mpr ⟨(deg_spec _).mpr ⟨x,rfl⟩,e x t⟩⟩

theorem eq_iff_push {U V L : M.obj} (m : Martin M U) (u : Ultra M (Deg M) V)
    (v : PushLaw M F U V) (l : CoinLaw M L) : V = L ↔ PushCoin M F := by
  constructor
  · intro a A s
    rw [← push_eval m v A s,a,l A,and_iff_right s]
  · intro h
    apply M.ext
    intro A
    rw [l A]
    constructor
    · intro k
      have s := u.sub k
      exact ⟨s,(h A s).mp ((push_eval m v A s).mp k)⟩
    · rintro ⟨s,g⟩
      exact (push_eval m v A s).mpr ((h A s).mpr g)

/-- Images of Martin measure, (1) iff (2), with existence of all three
laws as objects in M. No lifts of F or countability of M are needed. -/
theorem internal_laws (M : Model.{u}) (ad : AD M)
    (F : M.obj) (hf : Maps M (Deg M) (Deg M) F) :
    ∃ U V L, Ultra M (Deg M) U ∧ Martin M U ∧ Ultra M (Deg M) V ∧
      PushLaw M F U V ∧ CoinLaw M L ∧ (V = L ↔ FullImages M F) := by
  obtain ⟨U,u,m⟩ := martins_law ad
  obtain ⟨V,w,v⟩ := push_along u hf
  obtain ⟨L,l⟩ := coin_law M
  exact ⟨U,V,L,u,m,w,v,l,(eq_iff_push m w v l).trans (push_iff_images ad hf)⟩

/- A bridge toward clause (3). For any fixed positive internal target
there is a cone of hits. Conversely the internal relative complement
of a failed image gives a positive target missed throughout a cone. -/
def Pos (M : Model.{u}) (B : M.obj) :=
  M.sub B (C M) ∧ ¬ Fair (fun r : Real M => ¬ M.mem r.v B)

def Meets (M : Model.{u}) (F B d : M.obj) :=
  ∃ r : Real M, M.mem r.v B ∧ M.mem r.v (read M F d)

def FixedHits (M : Model.{u}) (F : M.obj) :=
  ∀ B, Pos M B → ∃ b : Real M, ∀ x, TLe b x → Meets M F B (degree x)

theorem images_to_hits (ad : AD M) (hf : Maps M (Deg M) (Deg M) F)
    (h : FullImages M F) : FixedHits M F := by
  intro B t
  have d : D (base M) (Meets M F B) := by
    unfold Meets
    apply D.exR
    have r := RV.view (V.last (base M))
    exact (r.v.mem (V.const _)).and (r.v.mem ((V.const F).rd (V.root M).up))
  rcases decision ad d with k|⟨b,k⟩
  · exact k
  apply False.elim
  apply t.2
  apply (full_on_base hf h b).mono
  rintro r ⟨x,l,e⟩ g
  exact k x l ⟨r,g,(member_degree (hf.2 _ ((deg_spec _).mpr ⟨x,rfl⟩)) _).mpr e⟩

theorem hits_to_images (hf : Maps M (Deg M) (Deg M) F)
    (h : FixedHits M F) : FullImages M F := by
  intro c hc
  obtain ⟨a,rfl⟩ := (deg_spec _).mp hc
  let B := diff M (C M) (M.sUnion (coneImage M F (degree a)))
  apply byContradiction
  intro k
  have p : Pos M B := by
    refine ⟨fun _ e => ((diff_spec _ _ _).mp e).1,fun t => k (t.mono ?_)⟩
    intro r e
    exact byContradiction fun u => e ((diff_spec _ _ _).mpr ⟨(C_spec _).mpr ⟨r,rfl⟩,u⟩)
  obtain ⟨b,g⟩ := h B p
  obtain ⟨r,hr,t⟩ := g (join a b) (join_r a b)
  exact ((diff_spec _ _ _).mp hr).2 ((M.union_spec _ _).mpr
    ⟨_,on_cone hf _ _ (join_l a b),t⟩)

theorem images_iff_hits (ad : AD M) (hf : Maps M (Deg M) (Deg M) F) :
    FullImages M F ↔ FixedHits M F :=
  ⟨images_to_hits ad hf,hits_to_images hf⟩

/-- In-model countable joins of bases, including nonstandard indices.
The sequence s is a single model object. -/
theorem joined_bases (s : M.obj) :
    ∃ b : Real M, ∀ n : N M, TLe (tape (val M (read M s n.v))) b := by
  let f : Fn M := fun k => val M (read M s (lo k).v) (hi k)
  have h : Inside f := graph_exists (by unfold f; fg)
  refine ⟨tape f,fun n => ?_⟩
  apply (row_comp (tape f) n).cong
  intro i
  rw [h.bit_tape,(fnVal M _).bit_tape]
  simp only [f,lo_cp,hi_cp]

def BankHits (M : Model.{u}) (F : M.obj) :=
  ∀ G, Maps M M.omega (M.power (C M)) G →
    ∃ b : Real M, ∀ x, TLe b x → ∀ n : N M,
      Pos M (read M G n.v) → Meets M F (read M G n.v) (degree x)

theorem hits_to_bank (ad : AD M) (h : FixedHits M F) : BankHits M F := by
  intro G hg
  obtain ⟨P,e⟩ := sep M.omega (p:=fun i => ¬ IU222FO.Typical M
    (IU222FO.single M M.empty) (fun g => ¬ M.mem (IU222FO.row M g M.empty).v (read M G i)))
    (by
      apply D.neg
      apply IU222FO.d_typical
        (R:=fun i g => ¬ M.mem (IU222FO.row M g M.empty).v (read M G i)) (V.const _)
      exact ((RV.view ((V.last _).rd (V.const _))).v.mem ((V.const G).rd (V.root M).up)).neg)
  let R := fun (n : N M) (q : Fn M) =>
    M.mem n.v P → ∀ x, TLe (tape q) x → Meets M F (read M G n.v) (degree x)
  have d : D (base M).up.up (fun a => R (val M a.1.2 0) (val M a.2)) := by
    unfold R Meets
    apply D.imp
    · fg
    apply D.allR
    apply D.imp
    · exact D.TLe (FnV.rd (V.last _).up).tape (RV.view (V.last _))
    apply D.exR
    iq
  have c (n : N M) : ∃ q, Inside q ∧ R n q := by
    by_cases g : M.mem n.v P
    · have p : Pos M (read M G n.v) := by
        refine ⟨?_,fun t => ((e _).mp g).2 ((fair_iff _).mp t)⟩
        exact (M.power_spec _ _).mp (hg.2 _ n.ok)
      obtain ⟨b,k⟩ := h _ p
      refine ⟨bit b,bitIn b,fun _ => ?_⟩
      have eq : tape (bit b) = b :=
        Real.by_bit fun i => ((bitIn b).bit_tape i).trans (bit_bool _ _)
      rwa [eq]
    · exact ⟨bit (blank M),bitIn _,fun u => (g u).elim⟩
  obtain ⟨s,r⟩ := IU222FO.choose_codes ad R d c
  obtain ⟨b,k⟩ := joined_bases s
  refine ⟨b,fun x t n p => r n ((e _).mpr ⟨n.ok,?_⟩) x ((k n).trans t)⟩
  exact fun g => p.2 ((fair_iff _).mpr g)

theorem bank_to_hits (h : BankHits M F) : FixedHits M F := by
  intro B p
  obtain ⟨G,g,e⟩ := IU882.realize M.omega (M.power (C M)) (fun _ => B)
    (V.const _) (fun _ _ => (M.power_spec _ _).mpr p.1)
  obtain ⟨b,k⟩ := h G g
  refine ⟨b,fun x t => ?_⟩
  have a := k x t 0
  rw [e _ (N.ok _)] at a
  exact a p

theorem push_iff_bank (ad : AD M) (hf : Maps M (Deg M) (Deg M) F) :
    PushCoin M F ↔ BankHits M F :=
  (push_iff_images ad hf).trans ((images_iff_hits ad hf).trans
    ⟨hits_to_bank ad,bank_to_hits⟩)

/-- Every assignment of targets to tape codes, for every fixed oracle.
The common lower bound may depend on the oracle. -/
def OracleHits (M : Model.{u}) (F : M.obj) :=
  ∀ H, Maps M (C M) (M.power (C M)) H → ∀ a : Real M,
    ∃ b : Real M, TLe a b ∧ ∀ x, TLe b x → ∀ z : Real M, TLe z a →
      Pos M (read M H z.v) → Meets M F (read M H z.v) (degree x)

theorem bank_to_oracle (h : BankHits M F) : OracleHits M F := by
  intro H g a
  let R := fun i w => ∃ z : Real M, w = z.v ∧ Gives a z (asN M i)
  let codeAt := fun i => view M (pick M.empty (R i))
  have d : RV (base M) codeAt := by
    apply RV.view
    apply V.pick (r:=R) (V.const _)
    apply D.exR
    have z := RV.view (V.last (base M).up)
    exact ((V.last _).up.eq z.v).and
      (dGives (RV.const _) z (Num.norm (V.root M).up.up))
  have allCodes (z : Real M) (e : TLe z a) : ∃ n : N M, codeAt n.v = z := by
    obtain ⟨n,k⟩ := codes_cover e
    have hz : R n.v z.v := ⟨z,rfl,by rwa [asN_v]⟩
    have unique (w) (hw : R n.v w) : w = z.v := by
      obtain ⟨r,rfl,hr⟩ := hw
      rw [asN_v] at hr
      exact congrArg Real.v (gives_unique hr k)
    exact ⟨n,by unfold codeAt; rw [pick_spec hz unique,view_eq]⟩
  obtain ⟨G,hG,e⟩ := IU882.realize M.omega (M.power (C M))
    (fun i => read M H (codeAt i).v) ((V.const H).rd d.v)
    (fun i _ => g.2 _ ((C_spec _).mpr ⟨codeAt i,rfl⟩))
  obtain ⟨b,t⟩ := h G hG
  refine ⟨join a b,join_l a b,fun x l z k => ?_⟩
  obtain ⟨n,u⟩ := allCodes z k
  have q := t x ((join_r _ _).trans l) n
  rwa [e n.v n.ok,u] at q

theorem oracle_to_hits (h : OracleHits M F) : FixedHits M F := by
  intro B p
  obtain ⟨H,g,e⟩ := IU882.realize (C M) (M.power (C M)) (fun _ => B)
    (V.const _) (fun _ _ => (M.power_spec _ _).mpr p.1)
  obtain ⟨b,_,k⟩ := h H g (blank M)
  refine ⟨b,fun x t => ?_⟩
  have a := k x t (blank M) (TLe.refl _)
  rw [e _ ((C_spec _).mpr ⟨blank M,rfl⟩)] at a
  exact a p

theorem push_iff_oracle (ad : AD M) (hf : Maps M (Deg M) (Deg M) F) :
    PushCoin M F ↔ OracleHits M F :=
  ⟨fun p => bank_to_oracle ((push_iff_bank ad hf).mp p),fun h =>
    (push_iff_images ad hf).mpr (hits_to_images hf (oracle_to_hits h))⟩

/-- A tape z records the stage-indexed positive answers of a c.e.
enumeration of basic cylinders. Its complement is closed. -/
def Avoids (z r : Real M) :=
  ∀ w t : N M, M.mem (cp w t).v z.v → ¬ Cylinder w r

def closedSet (z : Real M) := collect M fun v =>
  M.mem v (C M) ∧ Avoids z (view M v)

theorem dAvoids {Γ : Type u} {A : Ctx M Γ} {z r : Γ → Real M} (a : RV A z) (b : RV A r) :
    D A (fun t => Avoids (z t) (r t)) := by
  apply D.allN
  apply D.allN
  have w := Num.norm (V.last A).up
  exact (((w.cp (Num.norm (V.last _))).v).mem a.up.up.v).imp
    (dCylinder w b.up.up).neg

theorem closed_spec (z : Real M) (v : M.obj) :
    M.mem v (closedSet z) ↔ M.mem v (C M) ∧ Avoids z (view M v) :=
  collect_spec _ (sep (C M) (dAvoids (RV.const _) (RV.view (V.root M)))) v

theorem closed_graph (M : Model.{u}) : ∃ H, Maps M (C M) (M.power (C M)) H ∧
    ∀ z : Real M, read M H z.v = closedSet z := by
  have d : V (base M) (fun i => closedSet (view M i)) := by
    apply V.spec (r:=fun i B =>
      ∀ v, M.mem v B ↔ M.mem v (C M) ∧ Avoids (view M i) (view M v))
    · apply D.all
      apply D.iff ((V.last _).mem (V.last _).up)
      exact ((V.last _).mem (V.const _)).and
        (dAvoids (RV.view (V.root M).up.up) (RV.view (V.last _)))
    · exact fun i B => ⟨fun k => M.ext _ _ fun v => (k v).trans (closed_spec _ _).symm,
        by rintro rfl; exact closed_spec _⟩
  obtain ⟨H,h,e⟩ := IU882.realize (C M) (M.power (C M)) _ d
    (fun _ _ => (M.power_spec _ _).mpr fun _ t => ((closed_spec _ _).mp t).1)
  exact ⟨H,h,fun z => (e _ ((C_spec _).mpr ⟨z,rfl⟩)).trans (by rw [view_eq])⟩

/-- This is a fixed-oracle consequence, not clause (3): z is computed
from a fixed a, not the variable x. No measure name is needed here. -/
theorem fixed_oracle_closed (ad : AD M) (hf : Maps M (Deg M) (Deg M) F)
    (h : FullImages M F) (a : Real M) :
    ∃ b : Real M, TLe a b ∧ ∀ x, TLe b x → ∀ z : Real M, TLe z a →
      (¬ Fair (fun r : Real M => ¬ Avoids z r)) →
      ∃ r : Real M, M.mem r.v (read M F (degree x)) ∧ Avoids z r := by
  obtain ⟨H,g,e⟩ := closed_graph M
  obtain ⟨b,k,q⟩ :=
    (push_iff_oracle ad hf).mp (images_to_push ad hf h) H g a
  refine ⟨b,k,fun x t z u p => ?_⟩
  have m := q x t z u
  rw [e] at m
  have pos : Pos M (closedSet z) := by
    refine ⟨fun _ v => ((closed_spec _ _).mp v).1,fun v => p (v.mono ?_)⟩
    intro r f l
    exact f ((closed_spec _ _).mpr ⟨(C_spec _).mpr ⟨r,rfl⟩,by rwa [view_eq]⟩)
  obtain ⟨r,v,y⟩ := m pos
  have w := ((closed_spec _ _).mp v).2
  rw [view_eq] at w
  exact ⟨r,y,w⟩

/-- §8.11.3, clauses (1) and (2) only. The numerical game formulation
of AD is expanded to raw strategies on histories. Both sides of the
equality are sets in M, tested at every internal subset of the degrees.
The final conjunct is an additional fixed-oracle consequence. -/
theorem images_of_martin_1_2 (M : Model.{u}) (ad : RawAD M)
    (F : M.obj) (hf : Maps M (Deg M) (Deg M) F) :
    ∃ U V L, Ultra M (Deg M) U ∧ Martin M U ∧ Ultra M (Deg M) V ∧
      (∀ A, M.sub A (Deg M) → (M.mem A V ↔ M.mem (inv M (Deg M) F A) U)) ∧
      (∀ A, M.mem A L ↔ M.sub A (Deg M) ∧ Fair (fun r : Real M => M.mem (degree r) A)) ∧
      (∀ a : Real M, TLe a (blank M) → ∀ A, M.sub A (Deg M) →
        (M.mem A L ↔ Fair (fun r : Real M => M.mem (degree (join a r)) A))) ∧
      (V = L ↔ ∀ c, M.mem c (Deg M) →
        Fair (fun r : Real M => M.mem r.v (M.sUnion (coneImage M F c)))) ∧
      (V = L → ∀ a : Real M, ∃ b : Real M, TLe a b ∧ ∀ x, TLe b x →
        ∀ z : Real M, TLe z a → (¬ Fair (fun r : Real M => ¬ Avoids z r)) →
          ∃ r : Real M, M.mem r.v (read M F (degree x)) ∧ Avoids z r) := by
  have det := (raw_ad_iff M).mp ad
  obtain ⟨U,V,L,u,m,w,v,l,e⟩ := internal_laws M det F hf
  exact ⟨U,V,L,u,m,w,v,l,fun _ ha => coin_prefix l ha,e,fun g =>
    fixed_oracle_closed det hf (e.mp g)⟩

end IU8113
