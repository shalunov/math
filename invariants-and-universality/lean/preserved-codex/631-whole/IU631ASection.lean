import IU631ATransport
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


theorem threeV {a b c : Γ → M.obj} (ha : V C a) (hb : V C b) (hc : V C c) :
    V C (fun t => IU631FO.triple M (a t) (b t) (c t)) :=
  ((ha.pair ha).pair (hb.pair hc)).su

def coord (M : Model.{u}) (U i : M.obj) := pick M.empty fun x => M.mem (M.ordered x i) U

theorem coordV {a b : Γ → M.obj} (ha : V C a) (hb : V C b) :
    V C (fun t => coord M (a t) (b t)) := by
  unfold coord; apply V.pick (V.const _); fo

def extract (n : N M) (K U : M.obj) := 
  let t := leastTable n K (tagsOf M U)
  IU631FO.triple M (coord M U (read M t (zero M))) (coord M U (read M t (one M)))
    (coord M U (read M t (two M)))

theorem tagsV (M : Model.{u}) : V (base M) (tagsOf M) :=
  imgDef (f:=fun _ => snd M) (V.root M) (sndDef (by fo))

theorem extractV (n : N M) (K : M.obj) : V (base M) (extract n K) := by
  have d := leastV n K (tagsV M)
  exact threeV (coordV (V.root M) (d.rd (V.const _))) (coordV (V.root M) (d.rd (V.const _)))
    (coordV (V.root M) (d.rd (V.const _)))

theorem sections {F : M.obj → M.obj} (d : V (base M) F) (s : Size n B T)
    (b : ∀ t, M.mem t T → M.mem (M.ordered (F t) t) A) :
    ∃ U, Size n A U ∧ tagsOf M U = T ∧ ∀ t, M.mem t T → coord M U t = F t := by
  have h := d.ord (V.root M)
  obtain ⟨U,e⟩ := IU823FO.replace T h
  refine ⟨U,⟨?_,s.2.trans (Equinumerous.of_definable h ?_ ?_ ?_)⟩,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (e _).mp ht
    exact b _ hx
  · exact fun _ hx => (e _).mpr ⟨_,hx,rfl⟩
  · exact fun _ _ _ _ eq => (op_inj (M:=M) eq).2
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (e _).mp ht
    exact ⟨_,hx,rfl⟩
  · apply M.ext
    intro y
    rw [tagsOf,img_mem _ (sndDef (V.root M))]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (e _).mp hx
      rw [sndOp]; exact hz
    · exact fun hy => ⟨_,(e _).mpr ⟨y,hy,rfl⟩,(sndOp _ _).symm⟩
  · intro t ht
    apply pick_spec (p:=fun x => M.mem (M.ordered x t) U) ((e _).mpr ⟨_,ht,rfl⟩)
    intro x hx
    obtain ⟨y,_,r⟩ := (e _).mp hx
    obtain ⟨r₁,rfl⟩ := op_inj r
    exact r₁

theorem fillAll (h : three M ≤ n) (hk : M.Ordinal K) (b : M.sub B K) (s : Size n B T)
    (c : triple M.mem R X) (r : M.sub (cart M R B) A) :
    ∃ U, Size n A U ∧ tagsOf M U = T ∧ extract n K U = X := by
  let t := leastTable n K T
  have a : enumAt n K T t := leastE hk ⟨fun _ i => b _ (s.1 _ i),s.2⟩
  obtain ⟨i,j,k⟩ := first h
  obtain ⟨ij,ik,jk⟩ := distinct h a.1
  obtain ⟨sub,x,y,z,_,_,_,e⟩ := c
  let F := fun l => if l = read M t (one M) then y else if l = read M t (two M) then z else x
  have d : V (base M) F := V.ite ((V.root M).eq (V.const _)) (V.const _)
    (V.ite ((V.root M).eq (V.const _)) (V.const _) (V.const _))
  obtain ⟨U,u,w,q⟩ := sections d s (A:=A) (by
    intro l hl
    apply r
    refine (cart_spec (M:=M) _ _ _).mpr ⟨_,_,rfl,sub _ ((e _).mpr ?_),s.1 _ hl⟩
    unfold F
    split
    · exact .inr (.inl rfl)
    · split
      · exact .inr (.inr rfl)
      · exact .inl rfl)
  have m (l) (hl : M.mem l n.v) : M.mem (read M t l) T := by
    rw [← a.2]; exact (ranE _ _ _).mpr ⟨l,hl,rfl⟩
  refine ⟨U,u,w,?_⟩
  unfold extract
  rw [w]
  change IU631FO.triple M (coord M U (read M t (zero M))) (coord M U (read M t (one M)))
    (coord M U (read M t (two M))) = X
  rw [q _ (m _ i),q _ (m _ j),q _ (m _ k)]
  simp only [F,ite_eq_right ij,ite_eq_right ik,ite_eq_left (Eq.refl _),ite_eq_right (Ne.symm jk)]
  exact M.ext _ _ (fun l => (IU631FO.tripleMem M x y z l).trans (e l).symm)

def win (n : N M) (K g J f U : M.obj) :=
  let v := read M J (extract n K U)
  M.ordered (read M g (left M v)) (read M f (M.ordered (snd M v) (tagsOf M U)))

theorem winV (n : N M) (K g J f : M.obj) : V (base M) (win n K g J f) := by
  have v := (V.const J).rd (extractV n K)
  exact ((V.const g).rd (leftV v)).ord ((V.const f).rd ((sndDef v).ord (tagsV M)))

theorem highPos (ad : AD M) (k : (model M).ordinal K) (o : M.mem M.omega K)
    (init : ∀ a, M.mem a K → ¬ (model M).full K a)
    (cf : ¬(model M).omegaCofinal M.omega K) (hn : three M ≤ n)
    (h : ∃ f, Rule n K (M.pair K K) f) : Unordered n (ProdQ M K) := by
  obtain ⟨G,hG,J,hJ,ontoJ⟩ := fixedJForRectangles M ad
  apply shiftGraph o k hG
  obtain ⟨f,hf⟩ := h
  by_cases e : n = three M
  · subst n
    exact ternaryU (printed_single_window_three ad hG k o init cf (rule3 hf))
  obtain ⟨g,hg,onto,_⟩ := supportGraphBijection ((quotient_iff _).mp hG)
  obtain ⟨q,hq⟩ := qPoint M
  apply makeU (winV n K g J f) ⟨_,(cart_spec (M:=M) _ _ _).mpr
    ⟨_,M.omega,rfl,(atG hg hq).1,o⟩⟩
  intro A hA y hy
  obtain ⟨z,γ,rfl,hz,hγ⟩ := (cart_spec (M:=M) _ _ _).mp hy
  obtain ⟨a,⟨ha,ea⟩,_⟩ := onto z hz
  obtain ⟨R,B,hR,hB,r⟩ := (printed_rectangles_6_3_3 ad hG k o init (to33 hA)).2.1 cf
  obtain ⟨x,T,hx,⟨s,_⟩,ez⟩ := hf.2 B (from33 hB) γ hγ
  obtain ⟨X,c,v⟩ := ontoJ R (from33 hR) (M.ordered a x) ⟨a,x,ha,hx,(op_iff _ _ _ _).mpr rfl⟩
  obtain ⟨U,m,p,t⟩ := fillAll hn (ordinal k) hB.1 s c (A:=A) r
  refine ⟨U,m,?_⟩
  unfold win
  rw [t,p,read_spec hJ v]
  change M.ordered (read M g (left M (M.ordered a x)))
    (read M f (M.ordered (snd M (M.ordered a x)) T)) = _
  rw [leftE,sndOp,read_spec hg ea,read_spec hf.1 ez]

end IU631Arbitrary
