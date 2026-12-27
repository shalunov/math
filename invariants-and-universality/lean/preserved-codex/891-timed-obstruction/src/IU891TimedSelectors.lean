import IU891TimedCategory
import IU892DPasteFlatten

/-! Recover the actual §8.2.1 evaluator from its real code. The relation on
    codes is internal. Existence at each good prefix is separate from
    selection on a large set of prefixes. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Word Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

open IU891.RandomSection
open IU821FO (Borel)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R U : Γ → Real M}
variable {G H F : M.obj} {C E : Real M} {i : N M}

def reader (C : Real M) := pick M.empty (fun G => Borel G C)

theorem readerV (h : RV A R) : V A (fun t => reader (R t)) :=
  V.pick (r:=fun t G => Borel G (R t)) (V.const M.empty)
    (IU821FO.borelD (V.last _) h.up)

theorem reader_eq (h : Borel G C) : reader C = G :=
  pick_spec h fun _ k => M.ext _ _ fun x => (k.1 x).trans (h.1 x).symm

def agreesOn (g : M.obj) (C E : Real M) :=
  ∀ z, AllOpen E z → degree (eval (reader C) z) = read M g (IU882.cls z)

def goodCode (g : M.obj) (C : Real M) :=
  Borel (reader C) C ∧ ∃ E, Dense E ∧ agreesOn g C E

theorem evalV (h : V A L) (u : RV A U) : RV A (fun t => eval (L t) (U t)) :=
  RV.view (h.rd u.v)

theorem goodCodeD (h : V A L) (c : RV A R) : D A (fun t => goodCode (L t) (R t)) := by
  unfold goodCode agreesOn
  apply D.and (IU821FO.borelD (readerV c) c)
  apply D.exR
  apply D.and (IU821FO.denseD (RV.view (V.last _)))
  apply IU821FO.allR
  have z := RV.view (V.last A.up)
  apply D.imp (IU821FO.allOpenD (RV.view (V.last A)).up z)
  exact (V.degree (evalV (readerV c.up.up) z)).eq (h.up.up.rd (IU882.vCls z))

theorem good_exists (ad : AD M) (hg : Maps M (IU882.Q M) (degrees M) g) :
    ∃ C, goodCode g C := by
  obtain ⟨G,C,E,h,d,e⟩ := selector ad hg
  exact ⟨C,by rw [goodCode,reader_eq h]; exact ⟨h,E,d,by rwa [agreesOn,reader_eq h]⟩⟩

def point (u C : Real M) (i : N M) (z : Real M) :=
  pull u (enum (eval (reader C) z) i)

theorem pointV (hu : RV A U) (hc : RV A R) (hi : Num A j) {Z : Γ → Real M} (hz : RV A Z) :
    RV A (fun t => point (U t) (R t) (j t) (Z t)) :=
  pullV hu (enumV (evalV (readerV hc) hz) hi)

theorem captures (e : agreesOn g C E) (hz : AllOpen E v)
    (h : degree (join u w) = read M g (IU882.cls v)) : ∃ i, point u C i v = w := by
  obtain ⟨i,k⟩ := enum_all (h.trans (e v hz).symm)
  exact ⟨i,by rw [point,k,pull_join]⟩

def errorSet (E : Real M) :=
  cut M (bits M) (fun y => ¬ AllOpen E (decode M y))

theorem error_mem :
    M.mem y (errorSet E) ↔ M.mem y (bits M) ∧ ¬ AllOpen E (decode M y) :=
  mem_cut _ (IU821FO.allOpenD (RV.const _) (vDecode (V.root M))).neg _

theorem error_meager (h : Dense E) : MeagerIn (errorSet E) (bits M) M.omega := by
  apply avoided (fun y hy => (error_mem.mp hy).1)
  refine ⟨E,?_,?_⟩
  · intro n k z
    obtain ⟨x,hx,t⟩ := h n (Cyl z k)
    exact ⟨x,IU821FO.agreeCyl hx,t⟩
  · intro z hz he
    exact (error_mem.mp he).2 (by rw [decode_encode]; exact hz)

def levelSet (g d : M.obj) :=
  cut M (bits M) (fun y => read M g (IU882.cls (decode M y)) = d)

theorem level_mem :
    M.mem y (levelSet g d) ↔ M.mem y (bits M) ∧ read M g (IU882.cls (decode M y)) = d :=
  mem_cut _ (((V.const _).rd (IU882.vCls (vDecode (V.root M)))).eq (V.const _)) _

def diffuse (g : M.obj) :=
  ∀ d, IU882.Comeager M (fun z => read M g (IU882.cls z) ≠ d)

theorem level_meager (h : diffuse g) (d : M.obj) : MeagerIn (levelSet g d) (bits M) M.omega := by
  apply avoided (fun y hy => (level_mem.mp hy).1)
  obtain ⟨O,k,f⟩ := h d
  refine ⟨O,k,fun z hz he => f z hz ?_⟩
  have e := (level_mem.mp he).2
  rwa [decode_encode] at e

theorem point_meager (h : diffuse g) (hc : goodCode g C) (ha : Sub a (bits M))
    (f : ∀ y, M.mem y a → point u C i (decode M y) = w) : MeagerIn a (bits M) M.omega := by
  obtain ⟨_,E,l,e⟩ := hc
  obtain ⟨q,jq⟩ := (zf M).join (levelSet g (degree w)) (levelSet g (degree (join u w)))
  obtain ⟨p,jp⟩ := (zf M).join (errorSet E) q
  have m := IU.SmallTests.Paste.join_meager (zf M) (level_meager h _) (level_meager h _) jq
  apply (IU.SmallTests.Paste.join_meager (zf M) (error_meager l) m jp).down
  intro y hy
  apply (jp y).mpr
  by_cases o : AllOpen E (decode M y)
  · right
    apply (jq y).mpr
    have eq := (enum_degree (eval (reader C) (decode M y)) i).trans (e _ o)
    rcases pull_fiber (show pull u (enum (eval (reader C) (decode M y)) i) = w from f y hy)
      with k | k
    · exact .inl (level_mem.mpr ⟨ha y hy,eq.symm.trans (congrArg degree k)⟩)
    · exact .inr (level_mem.mpr ⟨ha y hy,eq.symm.trans (congrArg degree k)⟩)
  · exact .inl (error_mem.mpr ⟨ha y hy,o⟩)

end IU891.Timed
