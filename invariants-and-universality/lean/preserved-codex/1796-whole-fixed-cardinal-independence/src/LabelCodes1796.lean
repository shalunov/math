import ListProbes1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {B L j C S t V ω F n : M.obj}

structure Alphabet (M : ZFCModel.{0}) (B S L C j : M.obj) : Prop where
  rows : Rows M M.K S
  tests : M.sub B (M.power S)
  sequences : ∀ x, M.mem x L ↔ M.Map x M.omega M.K
  pairs : M.Product B L C
  code : M.Map j C M.K
  unique : M.InjOn j C

theorem alphabet_exists (cp : M.CountablePower M.K) (r : Rows M M.K S)
    (s : M.sub B (M.power S)) (a : M.AtMost B M.K) :
    ∃ L C j, Alphabet M B S L C j := by
  obtain ⟨L,q,h⟩ := cp
  obtain ⟨C,p⟩ := M.cartesian B L
  obtain ⟨j,m,k⟩ := prod_size M.laws.K_spec.1 p a (small_of_equinum h)
  exact ⟨L,C,j,r,s,q,p,m,k⟩

def HasCode (M : ZFCModel.{0}) (j V f y : M.obj) :=
  ∃ p, p = M.ordered V f ∧ M.atPair j p y

theorem Alphabet.unique_read (a : Alphabet M B S L C j) {f g H y : M.obj}
    (e : HasCode M j V f y) (d : HasCode M j H g y) : V = H ∧ f = g := by
  obtain ⟨_,rfl,r⟩ := e
  obtain ⟨_,rfl,q⟩ := d
  exact ordered_inj (a.unique _ _ (pair_domain a.code r).1 (pair_domain a.code q).1
    ((map_at a.code r).trans (map_at a.code q).symm))

def Digit (M : ZFCModel.{0}) (j V t k : M.obj) :=
  ∃ u, M.mem u V ∧ ∀ i x, M.atPair u i x ↔
    ∃ y f, M.atPair t i y ∧ HasCode M j V f y ∧ M.atPair f k x

def Output (M : ZFCModel.{0}) (O ω j t v : M.obj) :=
  ∃ V f y, M.atPair t O y ∧ HasCode M j V f y ∧
    ∀ k, M.mem k ω → (M.mem k v ↔ Digit M j V t k)

theorem output_formula (M : ZFCModel.{0}) (o w j t v : Nat) :
    M.D (fun s => Output M (s o) (s w) (s j) (s t) (s v)) := by
  unfold Output Digit HasCode
  sets16410

theorem alphabet_decoder (a : Alphabet M B S L C j) :
    ∃ R, Decoder M R ∧ ∀ t v, M.mem t S → M.mem v (M.power M.omega) →
      (M.atPair R t v ↔ Output M M.empty M.omega j t v) := by
  obtain ⟨R,r⟩ := M.relate S (M.power M.omega) (push M.empty (push M.omega (M.env j)))
    (fun s => Output M (s 2) (s 3) (s 4) (s 0) (s 1)) (by apply output_formula)
  change M.Rel S (M.power M.omega) R (Output M M.empty M.omega j) at r
  refine ⟨R,?_,r.2⟩
  intro t u v e d
  have inside {x y} (p : M.atPair R x y) : M.mem x S ∧ M.mem y (M.power M.omega) := by
    obtain ⟨i,z,h,g,l⟩ := r.1 _ p
    obtain ⟨rfl,rfl⟩ := ordered_inj l
    exact ⟨h,g⟩
  obtain ⟨ht,hu⟩ := inside e
  have hv := (inside d).2
  obtain ⟨V,f,y,p,q,b⟩ := (r.2 _ _ ht hu).mp e
  obtain ⟨W,g,z,p',q',b'⟩ := (r.2 _ _ ht hv).mp d
  obtain ⟨_,_,mt⟩ := (a.rows _).mp ht
  have yz := (map_at mt p).symm.trans (map_at mt p')
  subst z
  obtain ⟨rfl,rfl⟩ := a.unique_read q q'
  apply M.laws.ext
  intro k
  exact ⟨fun h => let hk := (M.laws.power_spec _ _).mp hu _ h;
                   (b' k hk).mpr ((b k hk).mp h),
         fun h => let hk := (M.laws.power_spec _ _).mp hv _ h;
                   (b k hk).mpr ((b' k hk).mp h)⟩

end IU1796.Lower
