import IU891TimedObstruction

/-! Scoped consequence of the original RandomInCategory witness. No
    uniform choice of codes on the prefix, and no null transport, is
    assumed. The relation of eligible real codes is built by separation. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

open IU891.Ordered
open IU.SmallTests (Probability Prefix Child)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R : Γ → Real M}
variable {W T : Word M} {G H F μ B : M.obj} {i k : N M}

open IU.SmallTests (FirstGood Miss)
open IU882 (Big)
variable {q p e : M.obj}


def histories (n : N M) := arrows M n.v (bits M)

def sectionAt (W T : Word M) (F : M.obj) (j : N M) (t x : M.obj) :=
  randSection W T F j t (replay W (randIndex W T F j t) x)

def eligible (W T : Word M) (F : M.obj) (j : N M) (t : M.obj) :=
  cut M (cross M (histories (randIndex W T F j t)) (bits M)) fun p =>
    goodCode (sectionAt W T F j t (first M p)) (decode M (second M p))

theorem eligible_read :
    Get (eligible W T F i t) x y ↔
    MapTo x (randIndex W T F i t).v (bits M) ∧ M.mem y (bits M) ∧
      goodCode (sectionAt W T F i t x) (decode M y) := by
  have d : D (base M) (fun p => goodCode (sectionAt W T F i t (first M p)) (decode M (second M p))) := goodCodeD (randSectionV W T F i t
    (replayV W (Num.const (randIndex W T F i t)) (IU881.firstV (V.root M))))
    (vDecode (IU881.secondV (V.root M)))
  have eq : M.mem (M.ordered x y) (cross M (histories (randIndex W T F i t)) (bits M)) ↔
      MapTo x (randIndex W T F i t).v (bits M) ∧ M.mem y (bits M) := by
    rw [mem_cross]
    constructor
    · rintro ⟨a,b,h,g,e⟩
      obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
      exact ⟨(arrow_power _ _ _).mp h,g⟩
    · exact fun h => ⟨x,y,(arrow_power _ _ _).mpr h.1,h.2,rfl⟩
  rw [get_iff,eligible,mem_cut _ d,eq,fst_pair,snd_pair,and_assoc]

theorem target_event (u : Real M) (e : M.obj)
    (h : Fair M (fun z => ¬ M.mem (encode z) e)) :
    Fair M (fun z => M.mem (degree (join u z)) (escaped u e)) :=
  h.mono fun z hz => escaped_mem.mpr ⟨z,rfl,hz⟩

/-- The real index, exact target parameter and full order remain fixed
    as the tested set varies. Each accepted row has actual selector codes.
    A table assigning any eligible code there has thin tests at every
    index and an index escaping a proposed common first-arm bound. -/
theorem random_in_category_obstruction (ad : AD M) (h : RandomInCategory W T F) :
    ∃ i t, T.site i t ∧
      let n := randIndex W T F i t
      let u := T.par i t
      let H := histories n
      W.cat n ∧
      (∀ A, M.sub A (degrees M) →
        (Fair M (fun z => M.mem (degree (join u z)) A) ↔
          Big M (wordLaw W.w n) (fun p => IU882.Comeager M (fun z =>
            M.mem (read M (randSection W T F i t p) (IU882.cls z)) A)))) ∧
      ∃ μ, IU822Internal.fairCoin μ ∧ Probability μ (bits M) M.omega ∧
        Prefix (schedule W n μ) n.v (bits M) M.omega ∧
        ∀ e, Fair M (fun z => ¬ M.mem (encode z) e) →
          ∃ B, M.mem B (wordLaw W.w n) ∧ M.mem M.empty (passed W n B) ∧
            (∀ j : N M, j < n → ∀ x, MapTo x j.v (bits M) → M.mem x (passed W n B) →
              if M.mem j.v W.tags then
                ∃ b, Miss b (passed W n B) x j.v (bits M) ∧ Fair M (fun z => ¬ M.mem (encode z) b)
              else IU.SmallTests.Step (schedule W n μ) (passed W n B) x j.v (bits M) M.omega) ∧
            ∀ x, M.mem x H → M.mem x (passed W n B) →
              (∃ y, Get (eligible W T F i t) x y) ∧
              ∀ L, Get (eligible W T F i t) x (read M L x) →
                (∀ j, Thin (test H u L j) x (bits M) M.omega) ∧
                (∃ j : N M, ∃ v, Get (bank H u L) j.v v ∧
                  ¬ FirstGood v x e (bits M) M.omega) := by
  obtain ⟨i,t,hi,cat,law,a⟩ := h
  let n := randIndex W T F i t
  let u := T.par i t
  obtain ⟨μ,c,p⟩ := fair_law ad
  refine ⟨i,t,hi,cat,law,μ,c,p,scheduled W n p,?_⟩
  intro e he
  have b := (law _ (escaped_sub u e)).mp (target_event u e he)
  have l : n ≤ W.n := le_of_lt cat.1
  have both := (wordUltra (valid_le W.valid l)).combine a b
    (fun _ _ v z => And.intro v z)
  obtain ⟨B,hB,g⟩ := both
  refine ⟨B,hB,passed_root hB,?_,?_⟩
  · intro j hj x hx ok
    split
    next tag =>
      obtain ⟨b,m⟩ := (zf M).miss (passed W n B) x j.v (bits M)
      exact ⟨b,m,(random_miss l hj hx tag m).mp ok⟩
    next tag => exact category_step l hj hx tag ok μ
  · intro x hx a
    have m : MapTo x n.v (bits M) := (arrow_power _ _ _).mp hx
    obtain ⟨⟨r,d⟩,q⟩ := g _ ((passed_end W B m).mp a)
    obtain ⟨C,o⟩ := good_exists ad r
    refine ⟨⟨encode C,eligible_read.mpr ⟨m,bit_mem _,by rwa [decode_encode]⟩⟩,?_⟩
    intro L hl
    have ok : goodCode (sectionAt W T F i t x) (assigned L x) := (eligible_read.mp hl).2.2
    obtain ⟨j,z⟩ := obstruct ad q hx ok
    exact ⟨test_thin hx d ok u, j,_,bank_entry _ _ _ j,z⟩

end IU891.Timed
