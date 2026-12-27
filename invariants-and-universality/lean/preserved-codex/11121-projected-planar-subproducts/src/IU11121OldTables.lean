import IU11121InternalCode
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} (R : RandomOver V W k)

theorem lift_set_product (pr : ProdSet V.toSets a d t) :
    ProdSet W.toSets (R.old a) (R.old d) (R.old t) := by
  intro z
  rw [R.membership]
  constructor
  · rintro ⟨p,m,rfl⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := (pr p).mp m
    exact ⟨_,_,(lift_mem R _ _).mpr hu,(lift_mem R _ _).mpr hv,lift_ordered R _ _⟩
  rintro ⟨u,v,hu,hv,rfl⟩
  obtain ⟨x,hx,rfl⟩ := (R.membership _ _).mp hu
  obtain ⟨y,hy,rfl⟩ := (R.membership _ _).mp hv
  exact ⟨_,(prod_mem pr).mpr ⟨hx,hy⟩,lift_ordered R _ _⟩

def OnBits {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (s Y : V.obj) (T : W.obj) :=
  W.sub T (R.old Y) ∧ ∃ q f, V.Map q V.omega Y ∧ V.Onto q V.omega Y ∧ V.Map f V.omega R.events ∧
    ∀ n, V.mem n V.omega → Extension.Controls V R.space (V.app f n) s ∧
      (W.mem (R.old (V.app q n)) T ↔ W.mem (R.old (V.app f n)) R.G)

def CodeSupport {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k) :=
  ∀ Y, V.AtMost Y V.omega → (∃ z, V.mem z Y) →
    ∀ T, W.sub T (R.old Y) → ∃ s, V.sub s R.bits ∧ V.AtMost s V.omega ∧ OnBits R s Y T

theorem OnBits.widen {R : RandomOver V W k} {U : W.obj}
    (h : OnBits R s Y U) (st : V.sub s t) : OnBits R t Y U := by
  obtain ⟨m,q,f,mq,oq,mf,h⟩ := h
  exact ⟨m,q,f,mq,oq,mf,fun n hn => ⟨fun a d ha hd eq =>
    (h _ hn).1 _ _ ha hd (fun z y hz => eq z y (st _ hz)),(h n hn).2⟩⟩

theorem support_step {R : RandomOver V W k} (all : CodeSupport R)
    (ys : V.AtMost Y V.omega) (ne : ∃ z, V.mem z Y) {U : W.obj} (sub : W.sub U (R.old Y))
    (ss : V.sub s R.bits) (sm : V.AtMost s V.omega) :
    ∃ t, V.sub t R.bits ∧ V.AtMost t V.omega ∧ V.sub s t ∧ OnBits R t Y U := by
  obtain ⟨r,rs,rm,h⟩ := all _ ys ne _ sub
  obtain ⟨t,ts,tm,st,rt⟩ := Extension.double_bound (V := V) ⟨V.omega_card,.inl rfl⟩ ss rs sm rm
  exact ⟨t,ts,tm,st,h.widen rt⟩

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization
variable (fair : FairProduct V.toSets k j x b μ)
  (P : Presentation (randomOrder V.laws fair.2.2.2.1))
  {G : Set V.obj} (gen : Generic (randomOrder V.laws fair.2.2.2.1) G)

theorem bank_support : CodeSupport (randomOver fair P gen) := by
  intro Y sm ne T sub
  obtain ⟨q,mq,oq⟩ := onto_of_small sm ne
  obtain ⟨τ,rfl⟩ := show ∃ τ, gen.name τ = T from Quotient.exists_rep T
  obtain ⟨p,gp⟩ := gen.nonempty
  obtain ⟨f,mf,_,s,_,_,_,_,_,_,sj,sw,_,_,_,_,_,_,_,_,_,_,_,ctrl,truth⟩ :=
    IU11122.read_bank fair P (gen.valid _ gp) τ mq
  obtain ⟨_,_,_,_,_,_,_,_,ev,_⟩ := truth gen gp
  refine ⟨s,sj,sw,sub,q,f,mq,oq,mf,fun n hn => ⟨?_,(ev n hn).2.symm⟩⟩
  intro u v hu hv eq
  refine (ctrl u v hu hv ?_).1 n hn
  intro i hi
  have m := (fair.2.1 _).mp hu
  exact (map_at ((fair.2.1 _).mp hv) ((eq i _ hi).mp (m.2 i (sj i hi)).2)).symm

end
end IU11121.Spectra
