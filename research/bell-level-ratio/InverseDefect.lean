import InverseCapstone

/-!
STATUS: PARTIAL. Local order of vanishing for the A261280 inverse-iterate certificate.

The explicit polynomial is the independently checked degree-36 table in InverseCapstone.
This proof checks the rational finite Taylor operations in Lean, relates them to the actual
principal complex logarithm and exponential near zero, and proves that all derivatives
of the continued defect of orders 0 through 37 vanish. This establishes the local
cancellation used in certificate.md. The global contour, iteration and numerical constant
identification require additional estimates.

Background on parabolic coordinates: Dudko and Sauzin, arXiv:1307.8093.
Source and certificate normalization: https://oeis.org/A261280.
-/

/-! Truncated rational polynomials, with evaluation into any algebra on a nilpotent input. -/
namespace BellJet
def add : List ℚ → List ℚ → List ℚ
  | [], t => t
  | s, [] => s
  | a::s, b::t => (a+b)::add s t

def scale (a : ℚ) (s : List ℚ) := s.map (a * ·)

def mul (s t : List ℚ) : List ℚ :=
  match s with
  | [] => []
  | a::v => add (scale a t) (0 :: mul v t)

def step (n : ℕ) (a : ℚ) (p s : List ℚ) : List ℚ := (add [a] (mul p s)).take n

def comp (n : ℕ) (s p : List ℚ) : List ℚ := s.foldr (fun a v => step n a p v) []

section
variable {R : Type*} [CommRing R] [Algebra ℚ R]
def eval (s : List ℚ) (z : R) : R := s.foldr (fun a v => algebraMap ℚ R a + z*v) 0

@[simp] theorem eval_nil (z : R) : eval [] z = 0 := rfl
@[simp] theorem eval_cons (a : ℚ) (s : List ℚ) (z : R) :
    eval (a::s) z = algebraMap ℚ R a + z*eval s z := rfl

theorem eval_add (s t : List ℚ) (z : R) : eval (add s t) z = eval s z + eval t z := by
  induction s generalizing t with
  | nil => simp [add]
  | cons a s ih =>
    cases t <;> simp [add,ih]
    ring

theorem eval_scale (a : ℚ) (s : List ℚ) (z : R) : eval (scale a s) z = (algebraMap ℚ R a)*eval s z := by
  induction s with
  | nil => simp [scale]
  | cons b s ih => rw [show scale a (b::s) = a*b :: scale a s by rfl,eval_cons,ih,eval_cons,map_mul]; ring

theorem eval_mul (s t : List ℚ) (z : R) : eval (mul s t) z = eval s z * eval t z := by
  induction s with
  | nil => simp [mul]
  | cons a s ih => simp [mul,eval_add,eval_scale,ih]; ring

theorem eval_split (s : List ℚ) (z : R) (n : ℕ) :
    eval s z = eval (s.take n) z + z^n * eval (s.drop n) z := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    cases s with
    | nil => simp
    | cons a s => simp only [eval_cons,List.take_succ_cons,List.drop_succ_cons]
                  rw [ih s]; ring

theorem eval_take (s : List ℚ) (z : R) (n : ℕ) (h : z^n=0) : eval (s.take n) z = eval s z := by
  simpa [h] using (eval_split s z n).symm

theorem eval_comp (s p : List ℚ) (z : R) (n : ℕ) (h : z^n=0) :
    eval (comp n s p) z = eval s (eval p z) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change eval (step n a p (comp n s p)) z = _
    simp [step,eval_take _ _ _ h,eval_add,eval_mul,ih]
end
end BellJet

namespace BellJet
open BellInverse
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def Qjet := (List.range 39).map fun (i : ℕ) => ((-2:ℚ)^i)/((i:ℚ)+1)
def pjet := 0 :: Qjet
def logTaylor := (List.range 38).map fun (i : ℕ) => ((-1:ℚ)^(i+1))/(i:ℚ)
def expTaylor := (List.range 38).map fun (i : ℕ) => (1:ℚ)/i.factorial

def invQ : List ℚ := [
  (1:ℚ)/1,
  (1:ℚ)/1,
  (-1:ℚ)/3,
  (1:ℚ)/3,
  (-19:ℚ)/45,
  (3:ℚ)/5,
  (-863:ℚ)/945,
  (275:ℚ)/189,
  (-33953:ℚ)/14175,
  (8183:ℚ)/2025,
  (-3250433:ℚ)/467775,
  (4671:ℚ)/385,
  (-13695779093:ℚ)/638512875,
  (2224234463:ℚ)/58046625,
  (-132282840127:ℚ)/1915538625,
  (2639651053:ℚ)/21049875,
  (-111956703448001:ℚ)/488462349375,
  (50188465:ℚ)/119119,
  (-2334028946344463:ℚ)/2998407344625,
  (301124035185049:ℚ)/208445430375,
  (-12365722323469980029:ℚ)/4593988395871875,
  (8519318716801273673:ℚ)/1692522040584375,
  (-1232577428602510264423:ℚ)/130523317365065625,
  (530916160966849:ℚ)/29878509375,
  (-101543126947618093900697699:ℚ)/3028793579456347828125,
  (439498633365840119748791:ℚ)/6930877756193015625,
  (-64252172543850268483123097:ℚ)/534492984609943734375,
  (928685729779901399375:ℚ)/4066631938850481,
  (-1718089509598695642524656240811:ℚ)/3952575621190533915703125,
  (5150046951561533494311:ℚ)/6213423857265625,
  (-44810233755305010150728029810063187:ℚ)/28304394023345413370350078125,
  (591196628282358511073053919767459:ℚ)/195202717402382161174828125,
  (-41879192008416382946708306724524546989:ℚ)/7217620475953080409439269921875,
  (2591732418410529996582054516791114419:ℚ)/232826466966228400304492578125,
  (-463005016262358027646662419618511917831:ℚ)/21652861427859241228317809765625,
  (8228101012669004096202109493:ℚ)/200074045475316796875,
  (-1645304068233045635570103155501936410743238637:ℚ)/20777977561866588586487628662044921875,
  (13801609725699893914072918474893017:ℚ)/90424266348848637525874983,
  (-524499877683882012195483088981269289370802701:ℚ)/1780969505302850450270368171032421875]

def logQ : List ℚ := [
  (0:ℚ)/1,
  (-1:ℚ)/1,
  (5:ℚ)/6,
  (-1:ℚ)/1,
  (251:ℚ)/180,
  (-19:ℚ)/9,
  (19087:ℚ)/5670,
  (-751:ℚ)/135,
  (1070017:ℚ)/113400,
  (-2857:ℚ)/175,
  (26842253:ℚ)/935550,
  (-434293:ℚ)/8505,
  (703604254357:ℚ)/7662154500,
  (-8181904909:ℚ)/49116375,
  (1166309819657:ℚ)/3831077250,
  (-5044289:ℚ)/9009,
  (8092989203533249:ℚ)/7815397590000,
  (-5026792806787:ℚ)/2612098125,
  (12600467236042756559:ℚ)/3508136593211250,
  (-69028763155644023:ℚ)/10257709336875,
  (8136836498467582599787:ℚ)/643158375422062500,
  (-1022779523247467:ℚ)/42869165625,
  (2107631965182159984187:ℚ)/46713608320128750,
  (-750218743980105669781:ℚ)/8770341483028125,
  (11816334311483623162503196771:ℚ)/72691045906952347875000,
  (-60007955763677117933251:ℚ)/193842789085206261,
  (11530311442441773989245967:ℚ)/19519614905196656250,
  (-495039379329744131149:ℚ)/438400728390625,
  (34185142547270714076093569761597:ℚ)/15810302484762135662812500,
  (-667272012962746289271605693:ℚ)/160915833619286484375,
  (104040979588491037207573398475788947:ℚ)/13063566472313267709392343750,
  (-2797003919958978741494058061079351:ℚ)/182608993699002666905484375,
  (6812318764047058972021555674853479046061:ℚ)/230963855230498573102056637500000,
  (-1740726613981851465468673146893:ℚ)/30611328957723469921875,
  (4753103407204587709249867266970593491351:ℚ)/43305722855718482456635619531250,
  (-205711851667807262194143053191:ℚ)/970032186437017796235,
  (306797385622752077898960879251403122169166917613:ℚ)/748007192227197189113554631833617187500,
  (-40535453426817961454404235990492618168562239:ℚ)/51051541921048129205129308751953125]

def eps : List ℚ := [
  (0:ℚ)/1,
  (0:ℚ)/1,
  (1:ℚ)/18,
  (-4:ℚ)/45,
  (73:ℚ)/540,
  (-22:ℚ)/105,
  (809:ℚ)/2430,
  (-284:ℚ)/525,
  (304727:ℚ)/340200,
  (-704846:ℚ)/467775,
  (7209337:ℚ)/2806650,
  (-942532256:ℚ)/212837625,
  (177192592991:ℚ)/22986463500,
  (-246838822:ℚ)/18243225,
  (274939655281:ℚ)/11493231750,
  (-20790637814876:ℚ)/488462349375,
  (255086623202393:ℚ)/3349456110000,
  (-8896839204930206:ℚ)/64965492466875,
  (2603285300450367451:ℚ)/10524409779633750,
  (-4808332922213952056:ℚ)/10719306257034375,
  (17309745480064498763:ℚ)/21203023365562500,
  (-661510527245995441942:ℚ)/443779279041223125,
  (36342579370571648473381:ℚ)/13313378371236693750,
  (-1686855137149803302650876:ℚ)/336532619939594203125,
  (2012050688739170365272763253:ℚ)/218073137720857043625000,
  (-17184736048666621834005086:ℚ)/1009597859818782609375,
  (1715473111948511551383098473:ℚ)/54518284430214260906250,
  (-1935699409404243174282325264:ℚ)/33214921186475074921875,
  (5128351261639138731925328455367:ℚ)/47430907454286406988437500,
  (-1895606832214270761654556046388218:ℚ)/9434798007781804456783359375,
  (1600760211483800253800139079057241:ℚ)/4281336911094264207279843750,
  (-128940137511713795577540814610361476:ℚ)/185067191691104625883058203125,
  (900676913142678297806638567116877464883:ℚ)/692891565691495719306169912500000,
  (-10514374021420747867822982955905816626:ℚ)/4330572285571848245663561953125,
  (84253777665333067820309301492533905429:ℚ)/18559595509593635338558122656250,
  (-58843118472943587198715365473812043930428504:ℚ)/6925992520622196195495876220681640625,
  (1879549905837639039698049616958466859472711573:ℚ)/118106398772715345649508626078992187500,
  (-36462081847469806174497726788508422223005162:ℚ)/1222233974227446387440448744826171875]

def expEps : List ℚ := [
  (1:ℚ)/1,
  (0:ℚ)/1,
  (1:ℚ)/18,
  (-4:ℚ)/45,
  (443:ℚ)/3240,
  (-608:ℚ)/2835,
  (301291:ℚ)/874800,
  (-4117:ℚ)/7290,
  (83102003:ℚ)/88179840,
  (-604677847:ℚ)/378897750,
  (8359863193691:ℚ)/3055431456000,
  (-4707238727959:ℚ)/993015223200,
  (177752308939326733:ℚ)/21449128821120000,
  (-1631156836467023:ℚ)/111714212610000,
  (204084978268917271:ℚ)/7879271811840000,
  (-6636530713158975813817:ℚ)/143575106046372000000,
  (2743224990109038169027903:ℚ)/33079704433084108800000,
  (-524280186903251959903067:ℚ)/3507334733418516000000,
  (7576507559617303746123893801447:ℚ)/28000315817384043893760000000,
  (-191207542322061376014290435011:ℚ)/388893275241445054080000000,
  (332921048391402439373405685187969:ℚ)/371372609788462055854080000000,
  (-10394128446356370023712893709331577:ℚ)/6339446503029606187821600000000,
  (114202348289922866046226218431360518039:ℚ)/37975820331748552907526512640000000,
  (-5250050041018780448920795214909827643:ℚ)/949395508293713822688162816000000,
  (27145364327723775445609467409223200826249:ℚ)/2663239347940807606501859328000000000,
  (-140762507958762694064075089789358813808481:ℚ)/7476489627812996353669282176000000000,
  (1259260457891347213193168790819142562496037:ℚ)/36138109305904497060532921958400000000,
  (-332843667331418432827339635282535945605929569321:ℚ)/5151600413148267007532282190551040000000000,
  (519051266371295203367956299986983721384790640667:ℚ)/4325542037862101743933811285360640000000000,
  (-649421128378372248866323830220718231133758510491:ℚ)/2909507115927867398990904314096640000000000,
  (3072090266382765140090179128761643724989752004793844791469:ℚ)/7388853925691618478017825803566555414528000000000000,
  (-2513117720432221223967834298755503946587071855064408401:ℚ)/3240725406005095823692028861213401497600000000000,
  (440224804714137354610882093972813327931876141417644111489217:ℚ)/303998561514169445952733404489595422769152000000000000,
  (-1462699435130001316648569133441004380925635888786177072387951:ℚ)/540309943316199601205053511885804364687360000000000000,
  (18434215194754956729969170667064443461033642376715177676945958569:ℚ)/3638862781324608268054218851740457210546749440000000000000,
  (-3281421656973820456702468926708313960956379934465421750598064620283:ℚ)/345824019729998759152297919825285629013614264320000000000000,
  (3883630490065009297320315821614827253975069331794813263863483959418863511:ℚ)/218331548547709616606757047851296328205372333595033600000000000000,
  (-2213614624798835057155633630287103885438347394173706890906250571956171:ℚ)/66333369784460386989900144746487599715173886074880000000000000]

def ap : List ℚ := [
  (1:ℚ)/1,
  (1:ℚ)/18,
  (-199:ℚ)/3240,
  (2953:ℚ)/34992,
  (-55469489:ℚ)/440899200,
  (7743891511:ℚ)/39680928000,
  (-189673315859:ℚ)/612220032000,
  (1350763470388091:ℚ)/2699890341120000,
  (-3510768544978375943:ℚ)/4276626300334080000,
  (4743803978841168989453:ℚ)/3464067303270604800000,
  (-18818916576703372078081507:ℚ)/8105917489653215232000000,
  (44824576908031929123689425847:ℚ)/11234801640659356311552000000,
  (-1714412528934710713926854204261:ℚ)/247624199426777649315840000000,
  (34347323546227747164998285353613827:ℚ)/2839259070627432527055421440000000,
  (-184947289583050283973708069063101948747:ℚ)/8688132756119943532789589606400000000,
  (620627972715703448165262662741601078076327:ℚ)/16420570909066693276972324356096000000000,
  (-1215855511983431011098042565023066680361000703:ℚ)/17970672802882589122318511775311462400000000,
  (16692625223388980807260134794504105350010679824633:ℚ)/137475646942051806785736615081132687360000000000,
  (-9691463707962998480974309492671453722462700088319011:ℚ)/44542109609224785398578663286286990704640000000000,
  (2302080112070160018761727275569759595133995581439525218433:ℚ)/5864859572246627493430852594905408066079948800000000000,
  (-7022497764250963680678626498275039812884701511006508559980397:ℚ)/9712207451640415129121491897163355757428395212800000000000,
  (24580365185812334081348719209676884299295520188468579731305033831:ℚ)/18356072083600384594039619685638742381539666952192000000000000,
  (-1321256975741923397370372366692748023728013445459600777439249337609:ℚ)/559154195777365561479976107347149383314592931774464000000000000,
  (786552293055395903027269756743377624904284482272365611532079892641771311:ℚ)/195608912308795794372540041633253268764944045322660741120000000000000,
  (-694657693104828918928718656778639500102398353674949071444165353225642965473:ℚ)/84503050117399783168937297985565412106455827579389440163840000000000000,
  (1576967251661798936387974947715461587115147280557306026924932605494928339878909:ℚ)/78289590549943916759456614310156190628039957904434334269440000000000000000,
  (-520646558535047443423912605889706639901298212062689913279781968293844173245513949363:ℚ)/18063287490045260250408867880096476926463891247542707339982274560000000000000000,
  (-1533832886247587578698664348098552648071834543090187669762676252880797830305009078687963:ℚ)/43893788600809982408493548948634438931307255731528778836156927180800000000000000000,
  (-1575176095572253270287441305502579924800613794195651035101705244518427209100755085285934569:ℚ)/137159310619811033030060641754692894772548912709881128107223166054563840000000000000000,
  (3150548356911302860853049866833807872488643251936291533926088326216643844587758938299316784422231:ℚ)/1789929003588533981042291374898742276781763310863948721799262317012058112000000000000000000,
  (-33040476404945155184359356638287682627481022674308265933559545670343935813303128047957831955946125959:ℚ)/10632178281315891847391210766898529124083674066531855407487618163051625185280000000000000000000,
  (-3269965097529985144269171774645592350054391333917591371454163979139820325447287333562224177994581100575291:ℚ)/100856843176562550064353025334799447271057732195121180395427545894707716507566080000000000000000000,
  (176699774849240872895351527113889178206933355875056881485766614409758888540638087548953069923366212796111983599:ℚ)/2033273958439501009297356990749556856984523881053642996771819325237307564792532172800000000000000000000,
  (32145208465366376079002966272200291340732833272499837137229527442525082307132763386966332874694114736545818871227:ℚ)/41647059700450468949056208707077130105131282253305653106291747558308989430578072780800000000000000000000,
  (-394089277481227700662365431221788815202449999278233277077362754422129264196130982630649070877127358938736409611595192461:ℚ)/136743122879265060737952174544642907444585949524858715296136198098000569716571432607023104000000000000000000000,
  (-32584453102300940613858405927979133914651510596151169801737227715862567193872846779450511625268474478453203517956927439699203:ℚ)/1636815180864802777033287529299375602111693815812558822094750291233066819507360048306066554880000000000000000000000,
  (197488129258471195210802957357220890799889588250361170105518640044061515202250592215403861593487801672066534012207158412490338631:ℚ)/1969790154800728370532630592402562867455558386343570788189453779049622126790000149561472094044160000000000000000000000,
  (1899864006038073491711243235166296076272563748052516330798370542724376495730062331038680217558416802375072058390826075822573:ℚ)/2378973616909092234942790570534496216733766167081607232112866882910171650712560567103227166720000000000000000000000]

theorem inv_cert : (mul Qjet invQ).take 39 = 1 :: List.replicate 38 0 := by decide +kernel

theorem eps_cert : add (add invQ.tail [-1]) (scale (-1/3) logQ) = eps := by decide +kernel

theorem log_cert : comp 38 logTaylor (add Qjet [-1]) = logQ := by decide +kernel

theorem exp_cert : comp 38 expTaylor eps = expEps := by decide +kernel

theorem ap_cert : comp 38 coefficients pjet = ap := by decide +kernel

theorem defect_cert : (mul expEps ap).take 38 = coefficients ++ [0] := by decide +kernel

end BellJet

namespace BellJet
open Asymptotics Filter Topology
noncomputable section
abbrev Small (n : ℕ) (f : ℂ → ℂ) := f =O[𝓝[≠] 0] (fun z => z^n : ℂ → ℂ)
abbrev Bdd (f : ℂ → ℂ) := f =O[𝓝[≠] 0] (fun _ => 1 : ℂ → ℂ)
abbrev Approximates (n : ℕ) (f : ℂ → ℂ) (s : List ℚ) := Small n (fun z => f z - eval s z)

theorem continuous_eval (s : List ℚ) : Continuous (eval s : ℂ → ℂ) := by
  induction s with
  | nil => exact continuous_const
  | cons a s ih => exact continuous_const.add (continuous_id.mul ih)

theorem eval_bdd (s : List ℚ) : Bdd (eval s) :=
  ((continuous_eval s).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ

theorem pow_bdd (n : ℕ) : Bdd (fun z : ℂ => z^n) :=
  (((continuous_id.pow n).continuousAt (x := (0:ℂ))).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ

theorem approx_bdd {s : List ℚ} {f : ℂ → ℂ} {n : ℕ} (h : Approximates n f s) : Bdd f := by
  have H := (h.trans (pow_bdd n)).add (eval_bdd s)
  simpa only [sub_add_cancel] using H

theorem small_mul_bdd {f g : ℂ → ℂ} {n : ℕ} (h : Small n f) (k : Bdd g) :
    Small n (fun z => f z*g z) := by simpa using h.mul k

theorem approx_refl (n : ℕ) (s : List ℚ) : Approximates n (eval s) s :=
  isBigO_refl_left _ _

theorem approx_add {n : ℕ} {a b : List ℚ} {f g : ℂ → ℂ}
    (hf : Approximates n f a) (hg : Approximates n g b) :
    Approximates n (fun z => f z+g z) (add a b) := by
  apply (hf.add hg).congr_left
  intro z; rw [eval_add]; ring

theorem approx_mul {n : ℕ} {a b : List ℚ} {f g : ℂ → ℂ}
    (hf : Approximates n f a) (hg : Approximates n g b) :
    Approximates n (fun z => f z*g z) (mul a b) := by
  apply ((small_mul_bdd hf (approx_bdd hg)).add (small_mul_bdd hg (eval_bdd a))).congr_left
  intro z; rw [eval_mul]; ring

theorem approx_take {n : ℕ} {a : List ℚ} {f : ℂ → ℂ} (hf : Approximates n f a) :
    Approximates n f (a.take n) := by
  have h := small_mul_bdd (isBigO_refl (fun z : ℂ => z^n) (𝓝[≠] 0)) (eval_bdd (a.drop n))
  apply (hf.add h).congr_left
  intro z
  linear_combination -(eval_split a z n)

theorem approx_comp {n : ℕ} {p : List ℚ} {f : ℂ → ℂ} (hf : Approximates n f p) (s : List ℚ) :
    Approximates n (fun z => eval s (f z)) (comp n s p) := by
  induction s with
  | nil => exact approx_refl n []
  | cons a s ih =>
    have ha := approx_refl n [a]
    have h := approx_take (approx_add ha (approx_mul hf ih))
    apply h.congr_left
    intro z
    simp [comp,step]

theorem approx_trans {n : ℕ} {f g : ℂ → ℂ} {a : List ℚ}
    (h : Small n (fun z => f z - g z)) (hg : Approximates n g a) : Approximates n f a := by
  apply (h.add hg).congr_left
  intro z
  ring

theorem eval_range (m : ℕ) (a : ℕ → ℚ) (z : ℂ) :
    eval ((List.range m).map a) z = ∑ j ∈ Finset.range m, (a j : ℂ)*z^j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append]
    have A := eval_split (((List.range m).map a) ++ [a m]) z m
    have hlen : ((List.range m).map a).length = m := by simp
    have ht := @List.take_left _ ((List.range m).map a) [a m]
    have hd := @List.drop_left _ ((List.range m).map a) [a m]
    rw [hlen] at ht hd
    rw [ht,hd,ih] at A
    simpa [Finset.sum_range_succ,mul_comm] using A

end
end BellJet

namespace BellJet
open Asymptotics Filter Set Topology Complex
noncomputable section

private theorem weaken {n m : ℕ} {f : ℂ → ℂ} (h : Small n f) (hlt : m<n) : Small m f :=
  h.trans ((isLittleO_pow_pow hlt).isBigO.mono nhdsWithin_le_nhds)

private theorem div_coordinate {n : ℕ} {f : ℂ → ℂ} (hf : Small (n+1) f) :
    Small n (fun z => f z / z) := by
  apply (hf.mul (isBigO_refl (fun z : ℂ => z⁻¹) (𝓝[≠] 0))).congr'
  · exact Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    simp [pow_succ,hz]

private theorem first_order {n : ℕ} (hn : 1<n) {f : ℂ → ℂ} {s : List ℚ}
    (hf : Approximates n f s) :
    Small 1 (fun z => f z - eval s (0:ℂ)) := by
  have ev : Small 1 (fun z : ℂ => eval s z - eval s 0) := by
    cases s with
    | nil => simpa using isBigO_zero (fun z : ℂ => z^1) (𝓝[≠] 0)
    | cons a l =>
      simpa using small_mul_bdd (isBigO_refl (fun z : ℂ => z^1) (𝓝[≠] 0)) (eval_bdd l)
  apply ((weaken hf hn).add ev).congr_left
  intro; ring

private theorem tend_zero {w : ℂ → ℂ} (hw : Small 1 w) : Tendsto w (𝓝[≠] 0) (𝓝 0) := by
  apply hw.trans_tendsto
  simp only [pow_one]
  exact (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds

private theorem log_error (m : ℕ) {w : ℂ → ℂ} (hw : Small 1 w) :
    Small (m+1) (fun z => log (1+w z) - Complex.logTaylor (m+1) (w z)) := by
  have near : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖w z‖ < 1/2 :=
    (tend_zero hw).norm.eventually_lt_const (by norm_num)
  have en : (fun z => log (1+w z)-Complex.logTaylor (m+1) (w z)) =O[𝓝[≠] 0]
       (fun z => w z^(m+1)) := by
    apply IsBigO.of_bound 2
    filter_upwards [near] with z hz
    have h := norm_log_sub_logTaylor_le m (z := w z) (by linarith)
    rw [norm_pow]
    have hi : (1-‖w z‖)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hi (pow_nonneg (norm_nonneg (w z)) (m+1))
    have hpos : 1 ≤ (m:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    calc
      _ ≤ _ := h
      _ ≤ ‖w z‖^(m+1) * 2 := by
        apply div_le_of_le_mul₀ (by positivity) (by positivity)
        exact hmul.trans (le_mul_of_one_le_right (by positivity) hpos)
      _ = _ := mul_comm _ _
  simpa using en.trans (hw.pow (m+1))

private theorem log_taylor_eval (z : ℂ) : eval logTaylor z = Complex.logTaylor 38 z := by
  rw [logTaylor,eval_range,Complex.logTaylor]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem exp_taylor_eval (z : ℂ) :
    eval expTaylor z = ∑ j ∈ Finset.range 38, z^j/(j.factorial : ℂ) := by
  rw [expTaylor,eval_range]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

private theorem exp_error {w : ℂ → ℂ} (hw : Small 1 w) :
    Small 38 (fun z => exp (w z)-eval expTaylor (w z)) := by
  have near : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖w z‖ < 1 := (tend_zero hw).norm.eventually_lt_const (by norm_num)
  have en : (fun z => exp (w z)-eval expTaylor (w z)) =O[𝓝[≠] 0] (fun z => w z^38) := by
    apply IsBigO.of_bound (39 * ((38:ℕ).factorial * (38:ℝ))⁻¹)
    filter_upwards [near] with z hz
    rw [exp_taylor_eval,norm_pow,mul_comm]
    exact Complex.exp_bound hz.le (by decide)
  simpa using en.trans (hw.pow 38)

def Q (z : ℂ) := log (1+2*z)/(2*z)
def pp (z : ℂ) := z * Q z
def epsilon (z : ℂ) := ((Q z)⁻¹-1)/z-1-log (Q z)/3
def multiplier (z : ℂ) := exp (epsilon z)

private theorem q_eval (z : ℂ) : Complex.logTaylor 40 (2*z) = 2*z*eval Qjet z := by
  rw [Qjet,eval_range,Complex.logTaylor,Finset.sum_range_succ' _ 39]
  simp only [pow_zero,Nat.cast_zero,div_zero,add_zero,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [show (-2:ℂ) = (-1:ℂ)*2 by norm_num]
  simp only [pow_succ,mul_pow]
  ring

theorem q_approx : Approximates 39 Q Qjet := by
  have hw : Small 1 (fun z : ℂ => 2*z) := by
    change (fun z : ℂ => 2*z) =O[𝓝[≠] 0] (fun z => z^1)
    simp only [pow_one]
    exact (isBigO_refl (fun z : ℂ => z) (𝓝[≠] 0)).const_mul_left 2
  have h := (div_coordinate (log_error 39 hw)).const_mul_left ((2:ℂ)⁻¹)
  apply h.congr'
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change z ≠ 0 at hz
    rw [q_eval,Q]
    field_simp
  · rfl

private theorem eval_zeros (k : ℕ) (z : ℂ) : eval (List.replicate k 0) z = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,ih]

private theorem eval_append_zero (s : List ℚ) (z : ℂ) : eval (s++[0]) z = eval s z := by
  induction s with
  | nil => simp
  | cons a s ih => simp [ih]

private theorem q_small : Small 1 (fun z => Q z - 1) := by
  have q0 : eval Qjet (0:ℂ) = 1 := by
    have ee : Qjet = 1 :: Qjet.tail := by decide +kernel
    rw [ee,eval_cons]; simp
  simpa only [q0] using first_order (by decide : 1<39) q_approx

private theorem q_tendsto : Tendsto Q (𝓝[≠] 0) (𝓝 1) := by
  simpa using (tend_zero q_small).add_const 1

private theorem inv_approx : Approximates 39 (fun z => (Q z)⁻¹) invQ := by
  have H := approx_take (approx_mul q_approx (approx_refl 39 invQ))
  rw [inv_cert] at H
  have H' : Small 39 (fun z => Q z * eval invQ z - 1) := by
    simpa [Approximates,eval_zeros] using H
  have B : Bdd (fun z => (Q z)⁻¹) := (q_tendsto.inv₀ one_ne_zero).isBigO_one ℂ
  apply (small_mul_bdd H' B).neg_left.congr' _ (Filter.EventuallyEq.rfl)
  filter_upwards [q_tendsto.eventually_ne one_ne_zero] with z hz
  field_simp [hz]
  ring

private theorem inv_shift : Approximates 38 (fun z => ((Q z)⁻¹-1)/z) invQ.tail := by
  have he : invQ = 1 :: invQ.tail := by decide +kernel
  apply (div_coordinate inv_approx).congr' _ (Filter.EventuallyEq.rfl)
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  conv_lhs => rw [he,eval_cons,map_one]
  field_simp [hz]
  ring

theorem logQ_approx : Approximates 38 (fun z => log (Q z)) logQ := by
  have H := approx_add (weaken q_approx (by decide : 38<39)) (approx_refl 38 [-1])
  have H' : Approximates 38 (fun z => Q z - 1) (add Qjet [-1]) := by
    simpa [Approximates,sub_eq_add_neg] using H
  rw [← log_cert]
  apply approx_trans _ (approx_comp H' BellJet.logTaylor)
  have L := log_error 37 q_small
  simpa only [log_taylor_eval,add_sub_cancel] using L

theorem epsilon_approx : Approximates 38 epsilon eps := by
  have h := logQ_approx.const_mul_left ((algebraMap ℚ ℂ) (-1/3))
  have h' : Approximates 38 (fun z => -(log (Q z)/3)) (scale (-1/3) logQ) := by
    apply h.congr_left
    intro z; rw [eval_scale]; norm_num; ring
  have M := approx_add (approx_add inv_shift (approx_refl 38 [-1])) h'
  rw [← eps_cert]
  apply M.congr_left
  intro z
  simp [epsilon]
  ring

theorem multiplier_approx : Approximates 38 multiplier expEps := by
  have e0 : eval eps (0:ℂ)=0 := by
    have ee : eps = 0 :: eps.tail := by decide +kernel
    rw [ee,eval_cons]; simp
  have es : Small 1 epsilon := by simpa only [e0,sub_zero] using first_order (by decide : 1<38) epsilon_approx
  rw [← exp_cert]
  exact approx_trans (exp_error es) (approx_comp epsilon_approx expTaylor)

theorem pp_approx : Approximates 38 pp pjet := by
  have B : Bdd (fun z : ℂ => z) := by simpa using pow_bdd 1
  apply (small_mul_bdd (weaken q_approx (by decide : 38<39)) B).congr_left
  intro z
  simp [pp,pjet]; ring

/-- The actual principal-logarithm and exponential defect vanishes to order at least 38. -/
theorem actual_defect :
    (fun z : ℂ => multiplier z * eval BellInverse.coefficients (pp z) -
      eval BellInverse.coefficients z) =O[𝓝[≠] 0] (fun z => z^38) := by
  have a := approx_comp pp_approx BellInverse.coefficients
  rw [ap_cert] at a
  have d := approx_take (approx_mul multiplier_approx a)
  rw [defect_cert] at d
  simpa only [Approximates,eval_append_zero] using d

def defect (z : ℂ) := multiplier z * eval BellInverse.coefficients (pp z) - eval BellInverse.coefficients z

/-- Give the removable defect its continuous value at the origin. -/
def regularDefect := Function.update defect 0 0

private theorem diff_eval (s : List ℚ) : Differentiable ℂ (eval s : ℂ → ℂ) := by
  induction s with
  | nil => exact differentiable_const _
  | cons a s ih => exact (differentiable_const _).add (differentiable_id.mul ih)

private theorem diff_defect : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ defect z := by
  have hg : Tendsto (fun z : ℂ => 1+2*z) (𝓝[≠] 0) (𝓝 1) := by
    have h : Continuous (fun z : ℂ => 1+2*z) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hg (isOpen_slitPlane.mem_nhds one_mem_slitPlane),
    q_tendsto (isOpen_slitPlane.mem_nhds one_mem_slitPlane)] with z hz hu hv
  change z ≠ 0 at hz
  change 1+2*z ∈ slitPlane at hu
  change Q z ∈ slitPlane at hv
  have qz := slitPlane_ne_zero hv
  have qd : DifferentiableAt ℂ Q z := by
    unfold Q
    exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1+2*z) z).clog hu).div
      (by fun_prop) (mul_ne_zero (by norm_num) hz)
  have pd : DifferentiableAt ℂ pp z := differentiableAt_id.mul qd
  have ep : DifferentiableAt ℂ epsilon z :=
    ((((qd.inv qz).sub_const 1).div differentiableAt_id hz).sub_const 1).sub ((qd.clog hv).div_const 3)
  exact (ep.cexp.mul ((diff_eval _).differentiableAt.comp z pd)).sub (diff_eval _ _)

theorem analytic_factor :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ z, regularDefect z = z^38*g z := by
  let f := fun z : ℂ => defect z/z^38
  have fd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f z := by
    filter_upwards [diff_defect,self_mem_nhdsWithin] with z hz hn
    exact hz.div (by fun_prop) (pow_ne_zero _ hn)
  have fb : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0:ℂ)) (fun z => ‖f z - f 0‖) := by
    have h := div_isBoundedUnder_of_isBigO actual_defect
    simpa only [f,defect,zero_pow (by decide : 38≠0),div_zero,sub_zero] using h
  let v := limUnder (𝓝[≠] 0) f
  let g := Function.update f 0 v
  have gc : ContinuousAt g 0 := continuousAt_update_same.mpr
    (tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under fd fb)
  have gd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [fd,self_mem_nhdsWithin] with z hz hn
    apply hz.congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds (show z ≠ 0 from hn)] with y hy
    exact Function.update_of_ne hy _ _
  refine ⟨g,analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt gd gc,fun z => ?_⟩
  by_cases hz : z=0
  · subst z; simp [regularDefect]
  · simp [regularDefect,g,f,hz]
    field_simp

theorem defect_derivatives : AnalyticAt ℂ regularDefect 0 ∧ ∀ j < 38, iteratedDeriv j regularDefect 0 = 0 := by
  obtain ⟨g,hg,eq⟩ := analytic_factor
  have hw : regularDefect = fun z : ℂ => z^38*g z := funext eq
  have ha : AnalyticAt ℂ regularDefect 0 := hw ▸ ((analyticAt_id (𝕜 := ℂ)).pow 38).mul hg
  refine ⟨ha,(natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ?_⟩
  apply (natCast_le_analyticOrderAt ha).2
  refine ⟨g,hg,Eventually.of_forall fun z => ?_⟩
  simpa using eq z

#print axioms actual_defect
#print axioms defect_derivatives
end
end BellJet

