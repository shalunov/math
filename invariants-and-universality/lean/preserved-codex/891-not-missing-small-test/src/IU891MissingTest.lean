import IU891MissingRepresentative

/-! The test reads a fixed table on the entire prefix space and evaluates
    the selected representative at the last (category) argument. -/
open IU823FO IU881 IU881.Freeze Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode encode_inj)
open IU.SmallTests (MapTo Get HasBoth MeagerIn Thin ManyThin Probability Prefix
  Large Child Miss OuterNull NullBorel Avoids CountableIn SecondGood VerticalNull CoversSecond)
open IU821FO (AllOpen Dense Borel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Missing
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {μ ν A B G H L R F x y r t p g q : M.obj}
variable {W T : Word M} {i n k b s : N M} {z v w C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {a : Γ → M.obj} {u : Γ → Real M}

def repValue (L p : M.obj) :=
  Uniform.answer (read M L (first M p)) (second M p)

theorem repValueV (L : M.obj) (h : V Δ a) : V Δ (fun j => repValue L (a j)) :=
  Uniform.answerV ((V.const L).rd (IU881.firstV h)) (IU881.secondV h)

def repTest (H L : M.obj) := graphOn M (cross M H (bits M)) (repValue L)

theorem rep_map (H L : M.obj) :
    MapTo (repTest H L) (cross M H (bits M)) (bits M) :=
  map_iff.mpr (maps_graph (repValueV L (V.root M)) (fun _ _ => bit_mem _))

theorem rep_eval (hx : M.mem x H) (hy : M.mem y (bits M)) :
    HasBoth (repTest H L) x y r ↔
      r = encode (eval (reader (assigned L x)) (decode M y)) := by
  have a : Get (repTest H L) (M.ordered x y)
      (encode (eval (reader (assigned L x)) (decode M y))) := by
    apply get_iff.mpr
    apply (mem_graph _ (repValueV L (V.root M)) _).mpr
    exact ⟨_,in_cross hx hy,by rw [repValue,fst_pair,snd_pair]; rfl⟩
  constructor
  · rintro ⟨p,k,h⟩
    rw [op_iff.mp k] at h
    exact (rep_map _ _).single h a
  · rintro rfl
    exact ⟨_,ordered _ _,a⟩

theorem rep_thin (hx : M.mem x H) (h : Stable g) (hc : Represents g (assigned L x)) :
    Thin (repTest H L) x (bits M) M.omega := by
  intro r hr
  obtain ⟨w,rfl⟩ := binary_iff.mp ((bits_spec r).mp hr)
  obtain ⟨a,e⟩ := sep (bits M) (p:=fun y => eval (reader (assigned L x)) (decode M y) = w)
    (((evalV (V.const _) (vDecode (V.root M))).v.eq (RV.const w).v).congr
      (fun _ => ⟨Real.ext,congrArg Real.v⟩))
  refine ⟨a,?_,rep_meager h hc (fun _ k => ((e _).mp k).1) (fun _ k => ((e _).mp k).2)⟩
  intro y
  refine (e y).trans (and_congr_right fun hy => ?_)
  rw [rep_eval hx hy]
  exact ⟨fun p => (congrArg encode p).symm,fun p => encode_inj p.symm⟩

def atHistory (W : Word M) (k : N M) (g x : M.obj) :=
  Ordered.sectionAt W.w k g (replay W k x)

def repCodes (W : Word M) (k : N M) (g : M.obj) :=
  cut M (cross M (histories k) (bits M)) fun p =>
    Represents (atHistory W k g (first M p)) (decode M (second M p))

theorem rep_codes (hx : MapTo x k.v (bits M)) (hy : M.mem y (bits M)) :
    Get (repCodes W k g) x y ↔ Represents (atHistory W k g x) (decode M y) := by
  have d : D (base M) (fun p => Represents (atHistory W k g (first M p))
      (decode M (second M p))) := representsD
    (sectionV _ _ _ (replayV W (Num.const k) (IU881.firstV (V.root M))))
    (vDecode (IU881.secondV (V.root M)))
  rw [get_iff,repCodes,mem_cut _ d,and_iff_right (in_cross (Uniform.member.mpr hx) hy),
    fst_pair,snd_pair]

theorem uniform_reps (ad : AD M) (hm : IU822Internal.fairCoin μ) (l : k ≤ W.n)
    (a : IU882.Big M (wordLaw W.w k) (fun p => Stable (Ordered.sectionAt W.w k g p))) :
    ∃ L B, MapTo L (histories k) (bits M) ∧
      Large (schedule W k μ) k.v B (bits M) M.omega ∧
      (∀ x, MapTo x k.v (bits M) → M.mem x B → Represents (atHistory W k g x) (assigned L x)) ∧
      ManyThin (schedule W k μ) k.v (repTest (histories k) L) (bits M) M.omega := by
  obtain ⟨A,hA,good⟩ := a
  have big := passed_large hm l hA
  have total : Uniform.TotalOn k (passed W k A) (repCodes W k g) := by
    intro x hx p
    obtain ⟨C,o⟩ := representative ad (good _ ((passed_end W A hx).mp p)).1
    exact ⟨encode C,bit_mem C,(rep_codes hx (bit_mem C)).mpr (by rwa [decode_encode])⟩
  obtain ⟨L,B,lm,lb,f⟩ := fixed_prefix_uniform (R:=repCodes W k g) ad hm W k big total
  have ok (x) (hx : MapTo x k.v (bits M)) (e : M.mem x B) :
      Represents (atHistory W k g x) (assigned L x) :=
    (rep_codes hx ((map_iff.mp lm).2 _ (Uniform.member.mpr hx))).mp (f x hx e).2
  refine ⟨L,B,lm,lb,ok,Uniform.many_thin lb ?_⟩
  intro x hx e
  exact rep_thin (Uniform.member.mpr hx)
    (good _ ((passed_end W A hx).mp (f x hx e).1)) (ok x hx e)

end IU891.Timed.Missing
